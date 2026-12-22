"""Rebuild-and-replay worker for the distributed clean room (same file on the Mac and on every VM).

For each target module M: compile the pinned source with stock Lean 4.33.1 and the certifier's exact flags against
dependency files whose SHA-256 equal the manifest, require exit 0, no output and an olean byte-identical to the
manifest, then replay M's declarations through the kernel with the stock LeanChecker function `replayFromImports`
(ReplayBatch.lean). One receipt line per module. By induction over the import graph, a complete set of such receipts
shows that the manifest is exactly what the sources build to.

mac mode: the base directory holds every manifest file (hashed at start), so every module is ready at once.
vm mode:  the base directory starts with the shipped files (hashed at start); everything else a target needs is
          rebuilt first, in import order, and must match the manifest before anything uses it.
"""
import argparse
import gzip
import hashlib
import json
import os
import platform
import re
import shutil
import signal
import subprocess
import sys
import threading
import time
from concurrent.futures import ThreadPoolExecutor

FLAGS = ["-DwarningAsError=true", "-t0", "-j2"]
ap = argparse.ArgumentParser()
ap.add_argument("--job", required=True)
ap.add_argument("--src", required=True)
ap.add_argument("--base", required=True)
ap.add_argument("--out", required=True)
ap.add_argument("--lean", required=True)
ap.add_argument("--libs", required=True)
ap.add_argument("--fc", required=True)
ap.add_argument("--driver", required=True)
ap.add_argument("--jobs", type=int, required=True)
ap.add_argument("--budget-gb", type=float, required=True)
ap.add_argument("--slice", default="0/1")
ap.add_argument("--mode", choices=["mac", "vm"], required=True)
ap.add_argument("--host", required=True)
ap.add_argument("--limit", type=int, default=0)
a = ap.parse_args()

J = json.load(open(a.job))
M = J["modules"]                 # name -> {src_sha, deps, olean_sha, cost, gb, unit, ship, official}
os.makedirs(a.out, exist_ok=True)
REC = os.path.join(a.out, "receipts.jsonl")
SNAP = os.path.join(a.out, "receipts.jsonl.gz")
SKIP = os.path.join(a.out, "skip.txt")
STOP = os.path.join(a.out, "STOP")
LOGS = os.path.join(a.out, "logs")
TMP = os.path.join(a.out, "tmp")
os.makedirs(LOGS, exist_ok=True)
os.makedirs(TMP, exist_ok=True)
env = {k: v for k, v in os.environ.items() if k not in ("LEAN_SYSROOT", "LEAN_SRC_PATH", "LEAN_OPTS", "LEAN_TRUST_LEVEL")}
env["LEAN_PATH"] = a.base + os.pathsep + a.libs
env["PATH"] = os.path.dirname(a.lean) + os.pathsep + env["PATH"]
VERSION = subprocess.run([a.lean, "--version"], env=env, capture_output=True, text=True).stdout.strip()
if "version 4.33.1," not in VERSION:
    sys.exit("wrong Lean: " + VERSION)


def say(s):
    print("[shard] %s %s" % (time.strftime("%H:%M:%S"), s), flush=True)


def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for c in iter(lambda: f.read(1 << 20), b""):
            h.update(c)
    return h.hexdigest()


def opath(m, root=None):
    return os.path.join(root or a.base, m.replace(".", "/") + ".olean")


def spath(m):
    return os.path.join(a.fc if M[m].get("official") else a.src, m.replace(".", "/") + ".lean")


def free_pct():
    if sys.platform == "darwin":
        try:
            t = subprocess.run(["/usr/bin/memory_pressure", "-Q"], capture_output=True, text=True, timeout=10).stdout
            return float(re.search(r"free percentage: (\d+)", t).group(1))
        except Exception:  # noqa: BLE001
            return 50.0
    d = {l.split(":")[0]: int(l.split()[1]) for l in open("/proc/meminfo")}
    return 100.0 * d["MemAvailable"] / d["MemTotal"]


# ------------------------------------------------------------ what this worker does, and in which order
i, n = map(int, a.slice.split("/"))
units = J.get("units") or sorted({r.get("unit") or m for m, r in M.items() if r.get("target")})
rank = {u: k for k, u in enumerate(units)}
targets = [m for m in J["order"] if M[m].get("target")]
mine = [m for m in targets if rank[M[m].get("unit") or m] % n == i]
rest = [m for m in reversed(targets) if rank[M[m].get("unit") or m] % n != i]  # help the others from their far end
key = {}
for k, m in enumerate(sorted(mine, key=lambda m: (rank[M[m].get("unit") or m], J["pos"][m]))):
    key[m] = k
for k, m in enumerate(rest):
    key[m] = 10**7 + k

lock = threading.Condition()
avail = set()                    # modules whose verified olean (and whole import closure) is in the base directory
building = set()
compiled = {}                    # target -> compile record, waiting for its replay
done = set()
failed = {}
running = {}                     # job id -> (est gb, start, pid holder, names)
replayq = []
receipts = 0
t0 = time.time()
if os.path.exists(REC):
    for line in open(REC):
        try:
            r = json.loads(line)
        except ValueError:
            continue
        if r.get("ok") and r["module"] in M and r["olean_sha"] == M[r["module"]]["olean_sha"] and r.get("replay"):
            done.add(r["module"])
skip = set()


def load_skip():
    try:
        s = set(open(SKIP).read().split())
    except OSError:
        return
    with lock:
        skip.update(s)


load_skip()


def verify_base(m):
    p = opath(m)
    return m, (os.path.isfile(p) and sha(p) == M[m]["olean_sha"]
               and all(os.path.isfile(p[:-6] + e) and sha(p[:-6] + e) == s for e, s in M[m].get("extra", {}).items()))


shipped = [m for m in M if a.mode == "mac" or M[m].get("ship")]
with ThreadPoolExecutor(8) as ex:
    bad = [m for m, ok in ex.map(verify_base, shipped) if not ok]
if bad:
    sys.exit("base files differ from the manifest: %s" % bad[:5])
say("%s | %s | %d targets (%d mine), %d base files verified, %d already done, %d to skip" % (
    a.host, VERSION, len(targets), len(mine), len(shipped), len(done), len(skip)))
present = set(shipped)
if a.mode == "mac":
    avail = set(M)
else:
    for m in J["order"]:
        if m in present and all(d in avail for d in M[m]["deps"]):
            avail.add(m)
users = {}
for m in M:
    for d in M[m]["deps"]:
        users.setdefault(d, []).append(m)


def make_available(m):           # under lock
    stack = [m]
    while stack:
        x = stack.pop()
        if x in avail or x not in present or not all(d in avail for d in M[x]["deps"]):
            continue
        avail.add(x)
        stack.extend(users.get(x, []))


def write(rec):
    global receipts
    with lock:
        with open(REC, "a") as f:
            f.write(json.dumps(rec) + "\n")
        receipts += 1


def depdigest(m):
    return hashlib.sha256("\n".join(" ".join([d, M[d]["olean_sha"], *(M[d].get("extra") or {}).values()]) for d in M[m]["deps"]).encode()).hexdigest()


def run(cmd, names, log, extra=None):
    e = dict(env, **(extra or {}))
    t = time.time()
    with open(log, "wb") as f:
        p = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=f, stderr=subprocess.STDOUT, env=e, cwd=TMP,
                             start_new_session=True)
        with lock:
            for v in running.values():
                if v["names"] == names:
                    v["pid"] = p.pid
        _, st, ru = os.wait4(p.pid, 0)
        p.returncode = os.waitstatus_to_exitcode(st)
    rss = ru.ru_maxrss / (2**30 if sys.platform == "darwin" else 2**20)
    return p.returncode, round(time.time() - t, 2), round(rss, 2), open(log, errors="replace").read()


def do_compile(m):
    want = M[m]
    s = spath(m)
    if sha(s) != want["src_sha"]:
        return fail(m, "source differs from the pinned hash")
    dst = os.path.join(TMP, m + ".olean")
    root = a.fc if want.get("official") else a.src
    log = os.path.join(LOGS, m + ".compile")
    rc, secs, rss, out = run([a.lean, *FLAGS, "-R", root, "-o", dst, s], [m], log)
    if rc != 0 or out.strip():
        if rc < 0:
            return "retry"
        return fail(m, "compile exit %s: %s" % (rc, out.strip()[:300]))
    got = sha(dst)
    if sha(s) != want["src_sha"]:
        return fail(m, "source changed during the build")
    if got != want["olean_sha"]:
        shutil.move(dst, os.path.join(LOGS, m + ".olean.differs"))
        return fail(m, "olean differs from the manifest: " + got)
    for e, s in want.get("extra", {}).items():
        if not os.path.isfile(dst[:-6] + e) or sha(dst[:-6] + e) != s:
            return fail(m, "companion file %s differs from the manifest" % e)
    os.unlink(log)
    for e in want.get("extra", {}):
        if a.mode == "vm":
            os.makedirs(os.path.dirname(opath(m)), exist_ok=True)
            os.replace(dst[:-6] + e, opath(m)[:-6] + e)
        else:
            os.unlink(dst[:-6] + e)
    if a.mode == "vm":
        os.makedirs(os.path.dirname(opath(m)), exist_ok=True)
        os.replace(dst, opath(m))
    else:
        os.unlink(dst)
    rec = {"module": m, "src_sha": want["src_sha"], "deps_sha": depdigest(m), "olean_sha": got, "flags": FLAGS,
           "compile": {"exit": rc, "secs": secs, "rss_gb": rss, "output": ""}, "host": a.host, "lean": VERSION}
    with lock:
        if a.mode == "vm":
            present.add(m)
            make_available(m)
        building.discard(m)
        want_replay = M[m].get("target") and m not in done and m not in skip
        if want_replay:
            compiled[m] = rec
            replayq.append(m)
    if not want_replay:
        write(dict(rec, ok=True, replay=None, at=time.strftime("%Y-%m-%dT%H:%M:%S%z")))


def do_replay(ms):
    lst = os.path.join(TMP, "replay_%d_%s.txt" % (threading.get_ident(), ms[0]))
    with open(lst, "w") as f:
        f.write("\n".join(ms) + "\n")
    log = os.path.join(LOGS, ms[0] + ".replay")
    rc, secs, rss, out = run([a.lean, a.driver], ms, log, {"REPLAY_LIST": lst})
    os.unlink(lst)
    ok = {l.split()[1]: int(l.split()[2]) for l in out.splitlines() if l.startswith("REPLAY_OK ")}
    bad = {l.split()[1]: l for l in out.splitlines() if l.startswith("REPLAY_FAIL ")}
    for m in ms:
        if m in ok and m not in bad and (rc == 0 or len(ms) > 1):
            rec = dict(compiled.pop(m), ok=True, at=time.strftime("%Y-%m-%dT%H:%M:%S%z"),
                       replay={"ok": True, "ms": ok[m], "batch_exit": rc, "batch": len(ms), "rss_gb": rss})
            if rc != 0:
                compiled[m] = rec
                with lock:
                    solo.append(m)
                continue
            write(rec)
            with lock:
                done.add(m)
        elif m in bad:
            fail(m, bad[m][:400])
        else:                    # the process died before reaching it: once more, alone
            if len(ms) == 1 and rc >= 0:
                fail(m, "replay exit %s: %s" % (rc, out[-300:]))
            else:
                with lock:
                    solo.append(m)
    if rc == 0 and not bad:
        os.unlink(log)


def fail(m, why):
    say("FAIL %s: %s" % (m, why))
    write({"module": m, "ok": False, "why": why, "host": a.host, "at": time.strftime("%Y-%m-%dT%H:%M:%S%z")})
    with lock:
        failed[m] = why
        building.discard(m)
        compiled.pop(m, None)


solo = []
retries = {}


def need(m):
    """Next module to compile so that m can be compiled (m itself when its imports are ready); None if blocked."""
    seen = set()
    stack = [m]
    while stack:
        x = stack.pop()
        if x in seen or x in avail or x in failed:
            continue
        seen.add(x)
        miss = [d for d in M[x]["deps"] if d not in avail]
        if not miss:
            if x not in building and x not in present:
                return x
            continue
        stack.extend(miss)
    return None


order = sorted(key, key=lambda m: key[m])
ptr = 0


def pick():
    """Under lock: ('replay', [..]) or ('compile', m) or None."""
    global ptr
    if solo:
        return "replay", [solo.pop(0)]
    qcost = sum(M[m]["cost"] for m in replayq)
    live = [r for r in running.values() if r["kind"] == "compile"]
    if replayq and (len(replayq) >= 24 or qcost > 90 or not live):
        ms, c = [], 0.0
        while replayq and len(ms) < 24 and (not ms or c + M[replayq[0]]["cost"] <= 120):
            m = replayq.pop(0)
            ms.append(m)
            c += M[m]["cost"]
        return "replay", ms
    while ptr < len(order) and (order[ptr] in done or order[ptr] in skip or order[ptr] in failed or order[ptr] in compiled):
        ptr += 1
    looked = 0
    for k in range(ptr, len(order)):
        m = order[k]
        if m in done or m in skip or m in failed or m in compiled or m in building:
            continue
        x = m if a.mode == "mac" else (need(m) if m not in present else None)
        if x is not None and x not in building and fits(M[x]["gb"]):
            return "compile", x
        looked += 1
        if looked > 400:
            break
    if replayq:
        ms = replayq[:24]
        del replayq[:24]
        return "replay", ms
    return None


def fits(gb):
    tot = sum(r["gb"] for r in running.values())
    return not running or tot + gb <= a.budget_gb


def worker(jid, kind, what):
    names = [what] if kind == "compile" else what
    try:
        r = do_compile(what) if kind == "compile" else do_replay(what)
        if r == "retry":
            with lock:
                building.discard(what)
                retries[what] = retries.get(what, 0) + 1
            if retries[what] > 3:
                fail(what, "killed four times (memory)")
    except Exception as e:  # noqa: BLE001
        for m in names:
            fail(m, "worker error %r" % e)
    finally:
        with lock:
            running.pop(jid, None)
            lock.notify_all()


def snapshot():
    if os.path.exists(REC):
        with lock:
            data = open(REC, "rb").read()
        with gzip.open(SNAP + ".tmp", "wb", 5) as f:
            f.write(data)
        os.replace(SNAP + ".tmp", SNAP)


jid = 0
last = lastsnap = lastmem = 0.0
fp = free_pct()
stopping = False


def on_term(*_):
    open(STOP, "w").close()


signal.signal(signal.SIGTERM, on_term)
while True:
    with lock:
        if os.path.exists(STOP) and not stopping:
            stopping = True
            say("stopping: no new jobs")
        if a.limit and len(done) >= a.limit:
            stopping = True
        if time.time() - lastmem > 4:
            fp = free_pct()
            lastmem = time.time()
            if fp < 12 and len(running) > 1:
                v = max((r for r in running.values() if r.get("pid")), key=lambda r: r["start"], default=None)
                if v:
                    say("free memory %.0f%%: stopping the newest job %s (it is repeated later)" % (fp, v["names"][0]))
                    try:
                        os.killpg(v["pid"], signal.SIGKILL)
                    except OSError:
                        pass
        floor = 38 if a.mode == "mac" else 15
        launched = False
        if not stopping and len(running) < a.jobs and (fp > floor or len(running) < 2):
            p = pick()
            if p:
                kind, what = p
                if kind == "compile":
                    building.add(what)
                g = M[what]["gb"] if kind == "compile" else max(M[m]["gb"] for m in what)
                jid += 1
                running[jid] = {"kind": kind, "gb": g, "start": time.time(), "pid": None, "names": [what] if kind == "compile" else what}
                threading.Thread(target=worker, args=(jid, kind, what), daemon=True).start()
                launched = True
        if not running and not launched:
            if stopping or not (replayq or solo):
                break
        if not launched:
            lock.wait(timeout=0.5)
    if time.time() - last > 60:
        last = time.time()
        load_skip()
        el = (time.time() - t0) / 3600
        say("%d replayed, %d receipts, %d failed, %d running, %d waiting for replay, free %.0f%%, %.0f receipts/h" % (
            len(done), receipts, len(failed), len(running), len(replayq), fp, receipts / max(el, 1e-6)))
    if time.time() - lastsnap > 240:
        lastsnap = time.time()
        snapshot()
snapshot()
left = [m for m in targets if m not in done and m not in skip]
say("END: %d replayed here, %d failed, %d targets not done" % (len(done), len(failed), len(left)))
sys.exit(1 if failed else 0 if not left else 3)
