#!/usr/bin/env python3
"""
Clean-room stock Lean 4.33.1 certification & incremental stage audit driver for
Faudree-Schelp v1.1.0 (all n >= 11), wrapping orch4/lean_build.py.

Enforces:
  - Stock Lean 4.33.1 (ELAN_HOME set to the local toolchain installation)
  - -DwarningAsError=true -t0 -j2 (JOBS=2), < 8 GB live RSS cap
  - ZERO sorry/admit/native_decide/Lean.ofReduceBool/Lean.trustCompiler/axiom/
    unsafe/implemented_by/extern/set_option across all proof modules
  - ZERO em dashes or triple hyphens in local Lean source files
  - Frozen-target signature binding + #print axioms strictly in
    [propext, Classical.choice, Quot.sound]
  - Per-module leanchecker AND transitive leanchecker --fresh
  - Pre/post-build SHA-256 immutability verification

Lane F changes, 21 Dec 2026 (the 18 Dec original is kept as cleanroom_certify.py.bak_20261221_laneF):
  - Every subprocess gets an explicit wall limit: --timeout-sec (compile and per-module leanchecker)
    and --fresh-timeout-sec, both 0 = none by default. The original passed none, so every process
    inherited lean_build.run_with_live_rss_cap's 900 s default; nine closure modules compile longer.
  - Subprocess output goes to files instead of pipes that were only read at exit (a child writing more
    than a pipe buffer would block until the timeout). The live RSS cap is unchanged (ps rss every 0.25 s).
  - --jobs N: DAG-parallel compile + per-module leanchecker with memory-aware admission and
    content-addressed resumable per-module receipts (OUT/_receipts/<Mod>.json, OUT/_dag_summary.json).
    Same gates: static scan, frozen bindings + axioms, per-module leanchecker, --fresh, SHA binding;
    in addition every olean digest is re-verified at the end, and --out may hold no build files of
    modules outside the closure.
  - --out may not overlap lean/build/olean or work_stage4/range1_olean.
  - --elan-home / --fc-dir for an install outside the Mac paths (Colab VM).
  - --fresh-targets / --fresh-max-rss-gb exist for the orchestrator's decision; the default is the
    original (every root and the referee, same cap); anything else is never reported as CLEAN_ROOM_LEAN_PASS:
    FULL_FRESH_BY_IMPORT_COVERAGE_CLEAN_ROOM_PASS when the --fresh targets' import closures still contain every
    root and the referee (e.g. --fresh on the referee alone, which imports the roots), else
    PER_MODULE_AND_CORE_FLOOR_CLEAN_ROOM_PASS (DAG + --fresh-floor) or PARTIAL_FRESH_CLEAN_ROOM_PASS. The receipt's
    "gates_passed" lists every gate that ran and passed.
  - --fresh-floor: also replays the non-local part of the environment (every Mathlib / core module the closure
    imports) with one leanchecker --fresh on a generated import-only module; with --jobs and a reduced
    --fresh-targets the status is PER_MODULE_AND_CORE_FLOOR_CLEAN_ROOM_PASS.
"""

from __future__ import annotations

import argparse
import graphlib
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path
from typing import Any

ORCH4_DIR = Path(__file__).resolve().parent
if str(ORCH4_DIR) not in sys.path:
    sys.path.insert(0, str(ORCH4_DIR))

import lean_build  # noqa: E402

INSTALL_DIR = Path.home() / ".local/share/left-to-solve"
DEFAULT_ELAN_HOME = INSTALL_DIR / "elan"
FORMAL_CONJECTURES_DIR = INSTALL_DIR / "formal-conjectures"
OFFICIAL_PREFIX = "FormalConjecturesForMathlib.Combinatorics.SimpleGraph."
OFFICIAL_MODULES = (
    OFFICIAL_PREFIX + "EdgeColouring",
    OFFICIAL_PREFIX + "Ramsey",
)
IMPORT_RE = re.compile(r"^\s*(?:public\s+)?import\s+([\w.]+)\s*$", re.MULTILINE)
EXTRA_BANNED_RE = re.compile(
    r"\b(?:sorryAx|postulate|nativeDecide|ofReduce\w*|reduceBool|reduceNat|"
    r"partial|opaque|elab|run_tac|run_cmd|initialize|builtin_initialize|"
    r"addDecl|mkSorry|mkSyntheticSorry|nonrec|unhygienic|meta|bv_decide|"
    r"evalExpr|evalConst|lcProof)\b|\bexact\?|#(?:eval|reduce|compile|exit|run|guard_msgs)\b|\+native\b"
)


def mathlib_olean_dirs() -> list[Path]:
    pkg_dir = FORMAL_CONJECTURES_DIR / ".lake" / "packages"
    if not pkg_dir.is_dir():
        raise lean_build.SecurityGateViolation(f"Formal-conjectures packages not found: {pkg_dir}")
    return sorted(p for p in pkg_dir.glob("*/.lake/build/lib/lean") if p.is_dir())


def check_file_security(path: Path, mod_name: str, *, allow_set_option: bool = False) -> list[str]:
    text = path.read_text(encoding="utf-8")
    hits = lean_build.scan_lean_source_security(text, filename=mod_name, allow_set_option=allow_set_option)
    stripped = lean_build.strip_lean_comments(text)
    for m in EXTRA_BANNED_RE.finditer(stripped):
        hits.append(f"{mod_name}: prohibited Lean construct `{m.group(0)}`")
    if "\u2014" in text or ("-" * 3) in text:
        hits.append(f"{mod_name}: forbidden punctuation (em dash or triple hyphen)")
    return hits


def resolve_module_path(src_root: Path, mod_name: str) -> tuple[Path, Path]:
    if mod_name in OFFICIAL_MODULES:
        p = FORMAL_CONJECTURES_DIR / (mod_name.replace(".", "/") + ".lean")
        return FORMAL_CONJECTURES_DIR, p
    p = src_root / (mod_name.replace(".", "/") + ".lean")
    return src_root, p


def collect_closure(src_root: Path, root_modules: list[str], mathlib_dirs: list[Path]) -> list[tuple[str, Path, Path, list[str]]]:
    """Return topologically sorted list of (mod_name, root_dir, file_path, deps) for all non-Mathlib deps."""
    visited: dict[str, tuple[Path, Path, list[str]]] = {}
    graph: dict[str, set[str]] = {}

    def visit(mod: str) -> None:
        if mod in visited:
            return
        root_dir, fpath = resolve_module_path(src_root, mod)
        if not fpath.is_file():
            raise lean_build.SecurityGateViolation(f"Missing Lean module {mod} at {fpath}")
        text = fpath.read_text(encoding="utf-8")
        deps = IMPORT_RE.findall(text)
        local_deps: set[str] = set()
        for dep in deps:
            if dep.startswith("Mathlib.") or dep.startswith("Batteries.") or dep.startswith("Aesop.") or dep.startswith("Qq.") or dep.startswith("Init.") or dep.startswith("Std.") or dep.startswith("Lean."):
                rel = dep.replace(".", "/") + ".olean"
                if dep.startswith("Mathlib.") and not any((d / rel).is_file() for d in mathlib_dirs):
                    raise lean_build.SecurityGateViolation(f"Missing installed Mathlib module {dep} imported by {mod}")
            else:
                local_deps.add(dep)
        visited[mod] = (root_dir, fpath, deps)
        graph[mod] = local_deps
        for dep in sorted(local_deps):
            visit(dep)

    for m in root_modules:
        visit(m)

    ts = graphlib.TopologicalSorter(graph)
    order = list(ts.static_order())
    return [(m, visited[m][0], visited[m][1], visited[m][2]) for m in order]


def make_lean_env(tc: dict[str, Path], olean_dirs: list[Path], mathlib_dirs: list[Path], elan_home: Path) -> dict[str, str]:
    env = os.environ.copy()
    env["ELAN_HOME"] = str(elan_home)
    env["PATH"] = f"{tc['bin_dir']}:{env.get('PATH', '')}"
    for k in ("LEAN_SYSROOT", "LEAN_SRC_PATH", "LEAN_OPTS", "LEAN_TRUST_LEVEL"):
        env.pop(k, None)
    all_paths = [str(p.resolve()) for p in olean_dirs + mathlib_dirs]
    env["LEAN_PATH"] = os.pathsep.join(all_paths)
    return env


LEAN_FLAGS = ["-DwarningAsError=true", "-t0", "-j2"]
# --fresh-floor: a generated module importing every non-local module the closure imports (Mathlib, Init, ...),
# with no declarations of its own; `leanchecker --fresh` on it replays exactly that part of the environment.
FLOOR_MODULE = "CleanRoomCoreFloor"
# Longest first, so that "X.olean.server" is not read as module "X.olean" plus ".server".
OLEAN_EXTS = (".olean.server", ".olean.private", ".olean", ".ilean")
OUTPUT_KEEP = 20000  # characters of each output stream kept in a receipt
CERTIFIER_DIR = Path(__file__).resolve().parent
# Output directories the certifier must never write into (the working build and the Range I base).
PROTECTED_OUT_DIRS = (
    CERTIFIER_DIR / "lean" / "build" / "olean",
    CERTIFIER_DIR / "work_stage4" / "range1_olean",
)


def _kill_group(pid: int) -> None:
    try:
        os.killpg(pid, signal.SIGKILL)
    except (ProcessLookupError, PermissionError):
        try:
            os.kill(pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            pass


def _maxrss_mb(ru: Any) -> float:
    v = float(ru.ru_maxrss) if ru is not None else 0.0
    return v / (1024.0 * 1024.0) if sys.platform == "darwin" else v / 1024.0


def run_capped(
    cmd: list[str],
    *,
    env: dict[str, str],
    cwd: Path,
    max_rss_gb: float,
    timeout_sec: float,
    log_base: Path | None = None,
    on_start: Any = None,
    poll_sec: float = 0.25,
) -> dict[str, Any]:
    """One subprocess under the live RSS cap (ps rss, sampled every poll_sec as in lean_build) and an
    optional wall limit (timeout_sec <= 0: none). Output goes to files, never to pipes, so a long
    output cannot block the child. Returns exit_code, stdout, stderr, elapsed_sec, peak_rss_mb
    (sampled, what the cap sees), maxrss_mb (kernel rusage peak) and violation (None or a message)."""
    t0 = time.monotonic()
    started = time.strftime("%Y-%m-%dT%H:%M:%S%z")
    max_rss_mb = max_rss_gb * 1024.0
    peak = 0.0
    tmpdir = None
    if log_base is None:
        tmpdir = tempfile.mkdtemp(prefix="cr_run_")
        log_base = Path(tmpdir) / "run"
    log_base.parent.mkdir(parents=True, exist_ok=True)
    out_p, err_p = Path(str(log_base) + ".out"), Path(str(log_base) + ".err")
    violation = None
    status = None
    ru = None
    with open(out_p, "wb") as fo, open(err_p, "wb") as fe:
        proc = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=fo, stderr=fe, env=env, cwd=str(cwd),
                                start_new_session=True)
        if on_start is not None:
            on_start(proc)
        try:
            while True:
                pid, st, r = os.wait4(proc.pid, os.WNOHANG)
                if pid != 0:
                    status, ru = st, r
                    break
                rss = lean_build._sample_rss_mb(proc.pid)
                if rss > peak:
                    peak = rss
                if rss > max_rss_mb:
                    violation = f"Live RSS cap exceeded ({rss:.1f} MB > {max_rss_mb:.1f} MB) for command: {cmd[0]} {cmd[-1]}"
                elif timeout_sec and timeout_sec > 0 and time.monotonic() - t0 > timeout_sec:
                    violation = f"Subprocess timed out after {timeout_sec}s: {cmd[0]} {cmd[-1]}"
                if violation:
                    _kill_group(proc.pid)
                    _, status, ru = os.wait4(proc.pid, 0)
                    break
                time.sleep(poll_sec)
        finally:
            if status is None:
                _kill_group(proc.pid)
                try:
                    _, status, ru = os.wait4(proc.pid, 0)
                except ChildProcessError:
                    pass
    code = os.waitstatus_to_exitcode(status) if status is not None else -9
    proc.returncode = code
    stdout = out_p.read_bytes().decode("utf-8", errors="replace")
    stderr = err_p.read_bytes().decode("utf-8", errors="replace")
    if tmpdir is not None:
        shutil.rmtree(tmpdir, ignore_errors=True)
    return {
        "exit_code": code,
        "stdout": stdout,
        "stderr": stderr,
        "started": started,
        "elapsed_sec": round(time.monotonic() - t0, 3),
        "peak_rss_mb": round(peak, 2),
        "maxrss_mb": round(_maxrss_mb(ru), 2),
        "violation": violation,
    }


def run_checked(cmd: list[str], **kw: Any) -> dict[str, Any]:
    """run_capped, raising SecurityGateViolation on a cap or timeout violation (the old behaviour)."""
    res = run_capped(cmd, **kw)
    if res["violation"]:
        raise lean_build.SecurityGateViolation(res["violation"])
    return res


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def olean_family(out_dir: Path, mod: str) -> list[Path]:
    base = str(out_dir / mod.replace(".", "/"))
    return [Path(base + ext) for ext in OLEAN_EXTS]


def olean_digest(out_dir: Path, mod: str) -> tuple[str, dict[str, str], int] | None:
    """SHA-256 of the module's .olean and its .olean.server / .olean.private / .ilean siblings."""
    files: dict[str, str] = {}
    total = 0
    for p in olean_family(out_dir, mod):
        if p.is_file():
            files[p.name] = sha256_file(p)
            total += p.stat().st_size
    main_name = mod.split(".")[-1] + ".olean"
    if main_name not in files:
        return None
    digest = hashlib.sha256("\n".join(f"{k} {v}" for k, v in sorted(files.items())).encode()).hexdigest()
    return digest, files, total


def build_files_of_other_modules(out_dir: Path, allowed: set[str]) -> list[str]:
    """Build products in out_dir that belong to no module of the closure (they could shadow imports)."""
    bad: list[str] = []
    if not out_dir.is_dir():
        return bad
    for p in out_dir.rglob("*"):
        if not p.is_file():
            continue
        name = p.name
        ext = next((e for e in OLEAN_EXTS if name.endswith(e)), None)
        if ext is None:
            continue
        rel = p.relative_to(out_dir).as_posix()
        mod = rel[: -len(ext)].replace("/", ".")
        if mod not in allowed:
            bad.append(rel)
    return bad


def system_free_pct() -> float | None:
    """System-wide free memory percentage (macOS memory_pressure; Linux MemAvailable/MemTotal)."""
    try:
        if sys.platform == "darwin":
            out = subprocess.run(["memory_pressure", "-Q"], capture_output=True, text=True, timeout=20).stdout
            m = re.search(r"free percentage:\s*(\d+)%", out)
            return float(m.group(1)) if m else None
        txt = Path("/proc/meminfo").read_text()
        tot = int(re.search(r"MemTotal:\s+(\d+)", txt).group(1))
        avail = int(re.search(r"MemAvailable:\s+(\d+)", txt).group(1))
        return 100.0 * avail / tot
    except Exception:
        return None


def physical_ram_gb() -> float:
    try:
        return os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES") / 2**30
    except (ValueError, OSError):
        return 16.0


def _write_json_atomic(path: Path, obj: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(path.name + f".tmp{os.getpid()}_{threading.get_ident()}")
    tmp.write_text(json.dumps(obj, indent=1) + "\n", encoding="utf-8")
    os.replace(tmp, path)


def _short(res: dict[str, Any]) -> dict[str, Any]:
    d = {k: res[k] for k in ("exit_code", "started", "elapsed_sec", "peak_rss_mb", "maxrss_mb", "violation")}
    for k in ("stdout", "stderr"):
        s = res[k]
        d[k] = s if len(s) <= OUTPUT_KEEP else s[:OUTPUT_KEEP] + f"\n[cut: {len(s)} characters in all]\n"
    return d


def check_out_dir(out_dir: Path) -> None:
    for p in PROTECTED_OUT_DIRS:
        p = p.resolve()
        if out_dir == p or p in out_dir.parents or out_dir in p.parents:
            raise lean_build.SecurityGateViolation(f"Refusing --out {out_dir}: overlaps the protected build directory {p}")


def dag_build(
    *,
    closure: list[tuple[str, Path, Path, list[str]]],
    out_dir: Path,
    env: dict[str, str],
    tc: dict[str, Path],
    lean_version: str,
    pre_hashes: dict[str, str],
    jobs: int,
    max_rss_gb: float,
    timeout_sec: float,
    mem_budget_gb: float,
    min_free_pct: float,
    low_mem_grace_sec: float,
    estimates: dict[str, tuple[float, float]],
    keep_going: bool,
    stop_file: Path,
) -> dict[str, Any]:
    """DAG-parallel compile + per-module leanchecker. One job per module: compile (same command and
    gates as the serial path), then `leanchecker Mod`; dependents start as soon as the olean is written.
    Every finished module gets a receipt out_dir/_receipts/<Mod>.json binding the source SHA-256, the
    olean digests of its local imports, the toolchain and flags, and its own olean digest. A receipt is
    reused (resume) only when all of these still match byte for byte; otherwise the module's build
    products are deleted and it is rebuilt."""
    rdir = out_dir / "_receipts"
    ldir = out_dir / "_logs"
    rdir.mkdir(parents=True, exist_ok=True)
    ldir.mkdir(parents=True, exist_ok=True)
    mods = [m for m, *_ in closure]
    local = set(mods)
    info = {m: (root_dir, fpath) for m, root_dir, fpath, _ in closure}
    deps = {m: sorted({d for d in all_deps if d in local and d != m}) for m, _, _, all_deps in closure}
    dependents: dict[str, list[str]] = {m: [] for m in mods}
    for m in mods:
        for d in deps[m]:
            dependents[d].append(m)

    def est(m: str) -> tuple[float, float]:
        return estimates.get(m, (20.0, 4.0))

    prio: dict[str, float] = {}
    for m in reversed(mods):  # mods is topological (imports first)
        prio[m] = est(m)[0] + max((prio[c] for c in dependents[m]), default=0.0)

    lock = threading.Condition()
    state = {m: "pending" for m in mods}
    waiting = {m: len(deps[m]) for m in mods}
    digest: dict[str, str] = {}
    receipts: dict[str, dict[str, Any]] = {}
    running: dict[str, float] = {}
    children: dict[str, subprocess.Popen] = {}
    resumed: list[str] = []
    failures: list[tuple[str, str]] = []
    flags = {"stop": None}
    t_start = time.monotonic()

    def rpath(m: str) -> Path:
        return rdir / f"{m}.json"

    def release(m: str) -> None:  # called under lock when m's olean is final
        for c in dependents[m]:
            waiting[c] -= 1

    def receipt_valid(m: str, rec: dict[str, Any] | None) -> tuple[str, int] | None:
        if not rec or rec.get("verdict") != "PASS" or rec.get("module") != m:
            return None
        root_dir, fpath = info[m]
        if rec.get("source") != str(fpath) or rec.get("source_sha256") != pre_hashes[m]:
            return None
        if rec.get("lean_version") != lean_version or rec.get("flags") != LEAN_FLAGS:
            return None
        if rec.get("deps") != deps[m] or rec.get("dep_olean_digests") != {d: digest.get(d) for d in deps[m]}:
            return None
        if (rec.get("leanchecker") or {}).get("exit_code") != 0:
            return None
        for part in ("compile", "leanchecker"):  # a receipt made under a looser cap or limit is not reused
            r = rec.get(part) or {}
            if r.get("violation") or float(r.get("peak_rss_mb", 1e18)) > max_rss_gb * 1024.0:
                return None
            if timeout_sec and timeout_sec > 0 and float(r.get("elapsed_sec", 1e18)) > timeout_sec:
                return None
        dg = olean_digest(out_dir, m)
        if dg is None or dg[0] != rec.get("olean_digest"):
            return None
        return dg[0], dg[2]

    def load(m: str) -> dict[str, Any] | None:
        try:
            return json.loads(rpath(m).read_text(encoding="utf-8"))
        except (OSError, ValueError):
            return None

    # Resume pre-pass (topological order, no Lean): a module counts as done only if its receipt is
    # valid against the current sources and the digests of its (already valid) imports.
    for m in mods:
        if all(state[d] == "done" for d in deps[m]):
            rec = load(m)
            ok = receipt_valid(m, rec)
            if ok:
                state[m] = "done"
                digest[m] = ok[0]
                receipts[m] = rec
                resumed.append(m)
                release(m)
    print(f"[cr-dag] {len(mods)} modules, {len(resumed)} resumed from valid receipts, jobs={jobs}, "
          f"memory budget {mem_budget_gb:.1f} GB, min free {min_free_pct:.0f}%", flush=True)

    def job(m: str) -> None:
        root_dir, fpath = info[m]
        rec: dict[str, Any] = {}
        try:
            with lock:
                dep_d = {d: digest[d] for d in deps[m]}
            old = load(m)
            ok = receipt_valid(m, old)
            if ok:
                with lock:
                    digest[m] = ok[0]
                    receipts[m] = old
                    resumed.append(m)
                    state[m] = "done"
                    release(m)
                return
            for p in olean_family(out_dir, m):
                p.unlink(missing_ok=True)
            rpath(m).unlink(missing_ok=True)
            dst = out_dir / (m.replace(".", "/") + ".olean")
            dst.parent.mkdir(parents=True, exist_ok=True)
            rec = {"module": m, "source": str(fpath), "source_sha256": pre_hashes[m], "lean_version": lean_version,
                   "flags": LEAN_FLAGS, "deps": deps[m], "dep_olean_digests": dep_d, "verdict": "RUNNING"}

            def reg(p: subprocess.Popen) -> None:
                with lock:
                    children[m] = p

            c = run_capped([str(tc["lean"]), *LEAN_FLAGS, "-R", str(root_dir), "-o", str(dst), str(fpath)],
                           env=env, cwd=out_dir, max_rss_gb=max_rss_gb, timeout_sec=timeout_sec,
                           log_base=ldir / f"{m}.compile", on_start=reg)
            rec["compile"] = _short(c)
            fail = None
            if c["violation"]:
                fail = c["violation"]
            elif c["exit_code"] != 0:
                fail = f"Lean compilation failed for {m} (exit={c['exit_code']})"
            elif c["stdout"].strip() or c["stderr"].strip():
                fail = f"Unexpected diagnostics for {m}"
            elif sha256_file(fpath) != pre_hashes[m]:
                fail = f"Source file mutated during build: {m}"
            dg = None if fail else olean_digest(out_dir, m)
            if not fail and dg is None:
                fail = f"No olean written for {m}"
            if fail:
                raise lean_build.SecurityGateViolation(fail)
            rec["olean_digest"], rec["olean_files"], rec["olean_bytes"] = dg
            with lock:
                digest[m] = dg[0]
                state[m] = "compiled"
                release(m)
                lock.notify_all()
            k = run_capped([str(tc["leanchecker"]), m], env=env, cwd=out_dir, max_rss_gb=max_rss_gb,
                           timeout_sec=timeout_sec, log_base=ldir / f"{m}.check", on_start=reg)
            rec["leanchecker"] = _short(k)
            if k["violation"]:
                raise lean_build.SecurityGateViolation(k["violation"])
            if k["exit_code"] != 0:
                raise lean_build.SecurityGateViolation(f"leanchecker failed for {m} (exit={k['exit_code']})")
            rec["verdict"] = "PASS"
            _write_json_atomic(rpath(m), rec)
            with lock:
                receipts[m] = rec
                state[m] = "done"
                n_done = sum(1 for s in state.values() if s == "done")
            cc, kk = rec["compile"], rec["leanchecker"]
            print(f"[cr-dag] ok {m}: compile {cc['elapsed_sec']:.0f}s {cc['peak_rss_mb']/1024:.2f}GB, "
                  f"check {kk['elapsed_sec']:.0f}s {kk['peak_rss_mb']/1024:.2f}GB ({n_done}/{len(mods)})", flush=True)
        except Exception as e:  # noqa: BLE001
            with lock:
                interrupted = flags["stop"] == "INTERRUPTED"
            if interrupted:
                for p in olean_family(out_dir, m):
                    p.unlink(missing_ok=True)
                with lock:
                    state[m] = "interrupted"
            else:
                rec["verdict"] = "FAIL"
                rec["reason"] = str(e)
                try:
                    _write_json_atomic(rpath(m), rec)
                except Exception:  # noqa: BLE001
                    pass
                with lock:
                    state[m] = "failed"
                    failures.append((m, str(e)))
                print(f"[cr-dag] FAIL {m}: {e}", flush=True)
        finally:
            with lock:
                running.pop(m, None)
                children.pop(m, None)
                lock.notify_all()

    def on_signal(signum: int, frame: Any) -> None:
        with lock:
            flags["stop"] = "INTERRUPTED"
            procs = list(children.values())
        for p in procs:
            _kill_group(p.pid)

    if stop_file.exists():
        print(f"[cr-dag] removing an old stop file {stop_file}", flush=True)
        stop_file.unlink()
    old_handlers = {s: signal.signal(s, on_signal) for s in (signal.SIGINT, signal.SIGTERM)}
    free_cache = {"t": -1e9, "v": None}
    low_since = None
    last_report = time.monotonic()

    def free_pct() -> float | None:
        if time.monotonic() - free_cache["t"] > 5:
            free_cache["v"] = system_free_pct()
            free_cache["t"] = time.monotonic()
        return free_cache["v"]

    try:
        with lock:
            while True:
                if flags["stop"] is None and stop_file.exists():
                    flags["stop"] = "STOP_FILE"
                    print(f"[cr-dag] stop file {stop_file} found: no new jobs, waiting for {len(running)}", flush=True)
                if failures and not keep_going and flags["stop"] is None:
                    # Stop at the first failure: the other running modules are killed and left without a
                    # receipt (rebuilt on a later run); only the failing module gets a FAIL receipt.
                    flags["stop"] = "INTERRUPTED"
                    print(f"[cr-dag] failure in {failures[0][0]}: stopping {len(children)} running jobs", flush=True)
                    for p in list(children.values()):
                        _kill_group(p.pid)
                if keep_going:  # modules below a failure are skipped
                    for m in mods:
                        if state[m] == "pending" and any(state[d] in ("failed", "skipped") for d in deps[m]):
                            state[m] = "skipped"
                pending = [m for m in mods if state[m] == "pending"]
                if not running and (not pending or flags["stop"] is not None):
                    break
                if flags["stop"] is None and len(running) < jobs:
                    ready = sorted((m for m in pending if waiting[m] == 0), key=lambda m: (-prio[m], m))
                    if ready:
                        fp = free_pct() if min_free_pct > 0 else None
                        if fp is not None and fp < min_free_pct:
                            if low_since is None:
                                low_since = time.monotonic()
                                print(f"[cr-dag] free memory {fp:.0f}% < {min_free_pct:.0f}%: not launching", flush=True)
                            elif time.monotonic() - low_since > low_mem_grace_sec:
                                flags["stop"] = "LOW_MEMORY"
                                print(f"[cr-dag] free memory below {min_free_pct:.0f}% for {low_mem_grace_sec:.0f} s: "
                                      f"stopping (resumable)", flush=True)
                        else:
                            low_since = None
                            for m in ready:
                                if len(running) >= jobs:
                                    break
                                g = est(m)[1]
                                if running and sum(running.values()) + g > mem_budget_gb:
                                    continue
                                state[m] = "running"
                                running[m] = g
                                threading.Thread(target=job, args=(m,), daemon=True).start()
                if time.monotonic() - last_report > 300:
                    last_report = time.monotonic()
                    cnt: dict[str, int] = {}
                    for s in state.values():
                        cnt[s] = cnt.get(s, 0) + 1
                    print(f"[cr-dag] {time.strftime('%H:%M:%S')} {cnt} running={sorted(running)} "
                          f"free={free_pct()}%", flush=True)
                lock.wait(timeout=1.0)
    finally:
        for s, h in old_handlers.items():
            signal.signal(s, h)

    counts: dict[str, int] = {}
    for s in state.values():
        counts[s] = counts.get(s, 0) + 1
    complete = all(s == "done" for s in state.values())
    summary = {
        "complete": complete,
        "stop_reason": flags["stop"],
        "counts": counts,
        "failures": failures,
        "resumed_modules": len(resumed),
        "jobs": jobs,
        "elapsed_sec": round(time.monotonic() - t_start, 1),
        "written": time.strftime("%Y-%m-%dT%H:%M:%S%z"),
    }
    if complete:
        summary["bundle_digest"] = hashlib.sha256(
            "\n".join(f"{m} {pre_hashes[m]} {digest[m]}" for m in sorted(mods)).encode()).hexdigest()
    _write_json_atomic(out_dir / "_dag_summary.json", summary)
    return {"summary": summary, "receipts": receipts, "digest": digest, "resumed": resumed}


def compile_and_certify(
    *,
    src_root: Path,
    root_modules: list[str],
    out_dir: Path,
    base_olean_dir: Path | None,
    clean: bool,
    check_bindings: list[dict[str, str]],
    referee_module_name: str,
    referee_src_path: Path | None,
    max_rss_gb: float,
    skip_compiled_in_base: bool,
    resume: bool = False,
    elan_home: Path = DEFAULT_ELAN_HOME,
    timeout_sec: float = 0.0,
    fresh_timeout_sec: float = 0.0,
    fresh_max_rss_gb: float | None = None,
    fresh_targets: list[str] | None = None,
    jobs: int | None = None,
    mem_budget_gb: float | None = None,
    min_free_pct: float = 0.0,
    low_mem_grace_sec: float = 120.0,
    estimates: dict[str, tuple[float, float]] | None = None,
    keep_going: bool = False,
    stop_file: Path | None = None,
    fresh_floor: bool = False,
) -> dict[str, Any]:
    t_start = time.monotonic()
    src_root = src_root.resolve()
    out_dir = out_dir.resolve()
    check_out_dir(out_dir)
    dag = jobs is not None
    if dag and (base_olean_dir is not None or skip_compiled_in_base or resume):
        raise lean_build.SecurityGateViolation("--jobs builds everything from source: no --base-olean, --skip-base or --resume")
    if clean and out_dir.exists():
        if out_dir.is_symlink():
            raise lean_build.SecurityGateViolation(f"Refusing to wipe symlink: {out_dir}")
        shutil.rmtree(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    fresh_max_rss_gb = max_rss_gb if fresh_max_rss_gb is None else fresh_max_rss_gb
    run_kw = {"cwd": out_dir, "max_rss_gb": max_rss_gb, "timeout_sec": timeout_sec}

    tc = lean_build.resolve_stock_lean_toolchain(elan_home=elan_home, version_prefix="4.33.1")
    mlibs = mathlib_olean_dirs()
    olean_dirs = [out_dir] + ([base_olean_dir.resolve()] if base_olean_dir else [])
    env = make_lean_env(tc, olean_dirs, mlibs, elan_home)

    ver = run_checked([str(tc["lean"]), "--version"], env=env, **run_kw)
    if ver["exit_code"] != 0 or not ver["stdout"].startswith("Lean (version 4.33.1,"):
        raise lean_build.SecurityGateViolation(f"Wrong Lean version: {ver['stdout']} {ver['stderr']}")

    closure = collect_closure(src_root, root_modules, mlibs)

    # Pre-build hashes & static security scan on all local modules
    pre_hashes: dict[str, str] = {}
    violations: list[str] = []
    for mod, root_dir, fpath, _ in closure:
        pre_hashes[mod] = hashlib.sha256(fpath.read_bytes()).hexdigest()
        if mod not in OFFICIAL_MODULES:
            violations.extend(check_file_security(fpath, mod, allow_set_option=False))
    if referee_src_path is not None:
        if not referee_src_path.is_file():
            raise lean_build.SecurityGateViolation(f"Missing referee file: {referee_src_path}")
        pre_hashes[referee_module_name] = hashlib.sha256(referee_src_path.read_bytes()).hexdigest()
        violations.extend(check_file_security(referee_src_path, referee_module_name, allow_set_option=False))
    if violations:
        raise lean_build.SecurityGateViolation("Static security scan failed:\n" + "\n".join(violations))

    peak_rss_mb = 0.0
    compile_receipts: list[dict[str, Any]] = []
    checker_receipts: list[dict[str, Any]] = []
    compiled_mods: list[str] = []
    dag_res: dict[str, Any] | None = None

    if dag:
        stray = build_files_of_other_modules(out_dir, {m for m, *_ in closure} | {referee_module_name, FLOOR_MODULE})
        if stray:
            raise lean_build.SecurityGateViolation(
                f"--out holds build files of {len(stray)} modules outside the closure (use --clean): {stray[:10]}")
        if mem_budget_gb is None:
            mem_budget_gb = 0.6 * physical_ram_gb()
        dag_res = dag_build(
            closure=closure, out_dir=out_dir, env=env, tc=tc, lean_version=ver["stdout"].strip(),
            pre_hashes=pre_hashes, jobs=max(1, jobs), max_rss_gb=max_rss_gb, timeout_sec=timeout_sec,
            mem_budget_gb=mem_budget_gb, min_free_pct=min_free_pct, low_mem_grace_sec=low_mem_grace_sec,
            estimates=estimates or {}, keep_going=keep_going, stop_file=stop_file or (out_dir / "_STOP"),
        )
        s = dag_res["summary"]
        if not s["complete"]:
            if s["failures"]:
                raise lean_build.SecurityGateViolation(
                    f"DAG build failed ({len(s['failures'])} modules): " + "; ".join(f"{m}: {r}" for m, r in s["failures"][:10]))
            raise IncompleteRun(s)
        for mod, *_ in closure:
            rec = dag_res["receipts"][mod]
            c, k = rec["compile"], rec["leanchecker"]
            compile_receipts.append({"module": mod, "elapsed_sec": c["elapsed_sec"], "peak_rss_mb": c["peak_rss_mb"],
                                     "maxrss_mb": c.get("maxrss_mb"), "olean_digest": rec["olean_digest"]})
            checker_receipts.append({"module": mod, "mode": "module", "elapsed_sec": k["elapsed_sec"],
                                     "peak_rss_mb": k["peak_rss_mb"], "maxrss_mb": k.get("maxrss_mb")})
            peak_rss_mb = max(peak_rss_mb, c["peak_rss_mb"], k["peak_rss_mb"])
            compiled_mods.append(mod)
    else:
        for mod, root_dir, fpath, _ in closure:
            rel_olean = mod.replace(".", "/") + ".olean"
            dst = out_dir / rel_olean
            if skip_compiled_in_base and base_olean_dir is not None and (base_olean_dir / rel_olean).is_file():
                continue
            if resume and not clean and dst.is_file() and dst.stat().st_mtime >= fpath.stat().st_mtime:
                continue
            dst.parent.mkdir(parents=True, exist_ok=True)
            res = run_checked([str(tc["lean"]), *LEAN_FLAGS, "-R", str(root_dir), "-o", str(dst), str(fpath)],
                              env=env, **run_kw)
            peak_rss_mb = max(peak_rss_mb, res["peak_rss_mb"])
            if res["exit_code"] != 0:
                raise lean_build.SecurityGateViolation(
                    f"Lean compilation failed for {mod} (exit={res['exit_code']}):\n{res['stdout']}\n{res['stderr']}"
                )
            if res["stdout"].strip() or res["stderr"].strip():
                raise lean_build.SecurityGateViolation(
                    f"Unexpected diagnostics for {mod}:\nSTDOUT: {res['stdout']}\nSTDERR: {res['stderr']}"
                )
            compile_receipts.append({"module": mod, "elapsed_sec": res["elapsed_sec"], "peak_rss_mb": res["peak_rss_mb"]})
            compiled_mods.append(mod)

    # Compile Referee / Binding check module and verify axioms
    axioms_receipts: dict[str, list[str]] = {}
    ref_olean = out_dir / (referee_module_name.replace(".", "/") + ".olean")
    ref_olean.parent.mkdir(parents=True, exist_ok=True)
    if referee_src_path is not None:
        ref_file = referee_src_path
        ref_root = src_root
        expected_axiom_names = [b["binding_name"] for b in check_bindings]
    else:
        lines = [f"import {m}" for m in root_modules]
        lines.append("")
        lines.append(f"namespace {referee_module_name}")
        lines.append("")
        expected_axiom_names = []
        for idx, b in enumerate(check_bindings):
            bname = b.get("binding_name", f"frozen_binding_{idx}")
            lines.append(f"theorem {bname} : {b['target_type']} :=")
            lines.append(f"  {b['candidate_theorem']}")
            lines.append("")
            expected_axiom_names.append(f"{referee_module_name}.{bname}")
        lines.append(f"end {referee_module_name}")
        lines.append("")
        for full_name in expected_axiom_names:
            lines.append(f"#print axioms {full_name}")
        ref_file = out_dir / f"{referee_module_name}.lean"
        ref_file.write_text("\n".join(lines) + "\n", encoding="utf-8")
        ref_root = out_dir

    ref_res = run_checked(
        [str(tc["lean"]), *LEAN_FLAGS, "-R", str(ref_root), "-o", str(ref_olean), str(ref_file)],
        env=env, log_base=(out_dir / "_logs" / f"{referee_module_name}.compile") if dag else None, **run_kw,
    )
    peak_rss_mb = max(peak_rss_mb, ref_res["peak_rss_mb"])
    if ref_res["exit_code"] != 0:
        raise lean_build.SecurityGateViolation(
            f"Referee check failed ({referee_module_name}):\n{ref_res['stdout']}\n{ref_res['stderr']}"
        )
    for full_name in expected_axiom_names:
        axioms_receipts[full_name] = lean_build.verify_axioms_output(ref_res["stdout"], full_name)

    # Per-module leanchecker on compiled modules (done inside the DAG in --jobs mode)
    if not dag:
        for mod in compiled_mods:
            chk = run_checked([str(tc["leanchecker"]), mod], env=env, **run_kw)
            peak_rss_mb = max(peak_rss_mb, chk["peak_rss_mb"])
            if chk["exit_code"] != 0:
                raise lean_build.SecurityGateViolation(f"leanchecker failed for {mod}: {chk['stdout']} {chk['stderr']}")
            checker_receipts.append({"module": mod, "mode": "module", "elapsed_sec": chk["elapsed_sec"], "peak_rss_mb": chk["peak_rss_mb"]})

    # Optional: replay the non-local part of the environment (Mathlib, Init, ...) once with --fresh. Together with
    # the per-module leanchecker of every closure module, bound to the exact olean bytes by the receipts, every
    # declaration of the final environment is then replayed by the kernel once.
    floor_imports: list[str] = []
    if fresh_floor:
        local = {m for m, *_ in closure}
        floor_imports = sorted({d for _, _, _, ds in closure for d in ds if d not in local})
        floor_file = out_dir / f"{FLOOR_MODULE}.lean"
        floor_file.write_text("".join(f"import {e}\n" for e in floor_imports), encoding="utf-8")
        fl = run_checked([str(tc["lean"]), *LEAN_FLAGS, "-R", str(out_dir), "-o", str(out_dir / f"{FLOOR_MODULE}.olean"),
                          str(floor_file)], env=env,
                         log_base=(out_dir / "_logs" / f"{FLOOR_MODULE}.compile") if dag else None, **run_kw)
        if fl["exit_code"] != 0 or fl["stdout"].strip() or fl["stderr"].strip():
            raise lean_build.SecurityGateViolation(f"Core floor module failed: {fl['stdout']} {fl['stderr']}")
        chk = run_checked([str(tc["leanchecker"]), "--fresh", FLOOR_MODULE], env=env, cwd=out_dir,
                          max_rss_gb=fresh_max_rss_gb, timeout_sec=fresh_timeout_sec,
                          log_base=(out_dir / "_logs" / f"{FLOOR_MODULE}.fresh") if dag else None)
        peak_rss_mb = max(peak_rss_mb, chk["peak_rss_mb"])
        if chk["exit_code"] != 0:
            raise lean_build.SecurityGateViolation(f"leanchecker --fresh failed for {FLOOR_MODULE}: {chk['stdout']} {chk['stderr']}")
        checker_receipts.append({"module": FLOOR_MODULE, "mode": "fresh_floor", "imports": floor_imports,
                                 "elapsed_sec": chk["elapsed_sec"], "peak_rss_mb": chk["peak_rss_mb"],
                                 "maxrss_mb": chk["maxrss_mb"]})
        if dag:  # progress record (not a resume receipt: resume reads only _receipts/<Mod>.json)
            _write_json_atomic(out_dir / "_receipts" / f"_fresh_floor_{FLOOR_MODULE}.json",
                               {"module": FLOOR_MODULE, "imports": floor_imports, **_short(chk)})

    # Transitive leanchecker --fresh (default: every root and the referee module, as before)
    default_fresh = list(root_modules) + [referee_module_name]
    targets = default_fresh if fresh_targets is None else list(fresh_targets)
    for fresh_mod in targets:
        chk = run_checked(
            [str(tc["leanchecker"]), "--fresh", fresh_mod], env=env, cwd=out_dir, max_rss_gb=fresh_max_rss_gb,
            timeout_sec=fresh_timeout_sec, log_base=(out_dir / "_logs" / f"{fresh_mod}.fresh") if dag else None,
        )
        peak_rss_mb = max(peak_rss_mb, chk["peak_rss_mb"])
        if chk["exit_code"] != 0:
            raise lean_build.SecurityGateViolation(
                f"leanchecker --fresh failed for {fresh_mod}: {chk['stdout']} {chk['stderr']}"
            )
        checker_receipts.append({"module": fresh_mod, "mode": "fresh", "elapsed_sec": chk["elapsed_sec"],
                                 "peak_rss_mb": chk["peak_rss_mb"], "maxrss_mb": chk["maxrss_mb"]})
        if dag:
            _write_json_atomic(out_dir / "_receipts" / f"_fresh_{fresh_mod}.json", {"module": fresh_mod, **_short(chk)})

    # Post-build SHA-256 immutability verification
    for mod, root_dir, fpath, _ in closure:
        actual = hashlib.sha256(fpath.read_bytes()).hexdigest()
        if actual != pre_hashes[mod]:
            raise lean_build.SecurityGateViolation(f"Source file mutated during build: {mod}")
    if referee_src_path is not None:
        if hashlib.sha256(referee_src_path.read_bytes()).hexdigest() != pre_hashes[referee_module_name]:
            raise lean_build.SecurityGateViolation(f"Referee file mutated during build: {referee_module_name}")
    if dag:  # every olean is still the one its receipt (and its dependents' receipts) bound
        for mod, *_ in closure:
            dg = olean_digest(out_dir, mod)
            if dg is None or dg[0] != dag_res["digest"][mod]:
                raise lean_build.SecurityGateViolation(f"Olean changed after its receipt was written: {mod}")

    full_fresh = set(default_fresh) <= set(targets)
    # What the --fresh runs replayed: a --fresh on X replays X and everything X imports (transitively).
    local_deps = {m: [d for d in ds if d != m] for m, _, _, ds in closure}
    ref_imports = (IMPORT_RE.findall(referee_src_path.read_text(encoding="utf-8")) if referee_src_path is not None
                   else list(root_modules))

    def _reach(start: list[str]) -> set[str]:
        seen_r: set[str] = set()
        stack = list(start)
        while stack:
            x = stack.pop()
            if x not in seen_r:
                seen_r.add(x)
                stack.extend(local_deps.get(x, []))
        return seen_r

    fresh_covered: set[str] = set()
    for t in targets:
        fresh_covered |= ({t} | _reach(ref_imports)) if t == referee_module_name else _reach([t])
    covered_fresh = set(default_fresh) <= fresh_covered
    n_built = len(closure) if dag else len(compiled_mods)
    gates_passed = ["certifier_static_scan", f"compile_{n_built}_modules_empty_diagnostics",
                    f"referee_types_and_axioms_{len(axioms_receipts)}_bindings",
                    f"per_module_leanchecker_{n_built}_modules" + ("_receipt_bound" if dag else "")]
    if fresh_floor:
        gates_passed.append(f"fresh_core_floor_{len(floor_imports)}_nonlocal_imports")
    gates_passed += [f"fresh_{t}" for t in targets]
    if covered_fresh:
        gates_passed.append("fresh_replay_covers_every_root_and_the_referee")
    receipt = {
        "status": ("CLEAN_ROOM_LEAN_PASS" if full_fresh else
                   "FULL_FRESH_BY_IMPORT_COVERAGE_CLEAN_ROOM_PASS" if covered_fresh else
                   "PER_MODULE_AND_CORE_FLOOR_CLEAN_ROOM_PASS" if (dag and fresh_floor) else
                   "PARTIAL_FRESH_CLEAN_ROOM_PASS"),
        "gates_passed": gates_passed,
        "fresh_covered_modules": len(fresh_covered & ({m for m, *_ in closure} | {referee_module_name})),
        "lean_version": ver["stdout"].strip(),
        "total_modules_in_closure": len(closure),
        "modules_compiled": len(compiled_mods),
        "root_modules": root_modules,
        "referee_module": referee_module_name,
        "axioms": axioms_receipts,
        "referee_stdout": ref_res["stdout"].strip(),
        "fresh_targets": targets,
        "timeout_sec": timeout_sec,
        "fresh_timeout_sec": fresh_timeout_sec,
        "max_rss_gb": max_rss_gb,
        "fresh_max_rss_gb": fresh_max_rss_gb,
        "peak_rss_mb": round(peak_rss_mb, 2),
        "elapsed_sec": round(time.monotonic() - t_start, 3),
        "compile_receipts": compile_receipts,
        "checker_receipts": checker_receipts,
        "source_hashes": pre_hashes,
    }
    if dag:
        receipt["mode"] = "dag"
        receipt["dag_summary"] = dag_res["summary"]
        receipt["olean_digests"] = dag_res["digest"]
    return receipt


class IncompleteRun(RuntimeError):
    """The DAG run stopped before every module was done (stop file, low memory, interrupt): resumable."""


def load_estimates(path: str | None) -> dict[str, tuple[float, float]]:
    if not path:
        return {}
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    return {m: (float(v[0]), float(v[1])) for m, v in raw.items()}


def main() -> int:
    global FORMAL_CONJECTURES_DIR
    ap = argparse.ArgumentParser(description="Clean-room stock Lean 4.33.1 certification runner for Faudree-Schelp v1.1.0.")
    ap.add_argument("--src", required=True, help="Lean source root directory (passed to -R).")
    ap.add_argument("--out", required=True, help="Output directory for .olean files.")
    ap.add_argument("--base-olean", default=None, help="Optional read-only base .olean directory for incremental audits.")
    ap.add_argument("--skip-base", action="store_true", help="Skip recompiling modules whose .olean already exists in --base-olean.")
    ap.add_argument("--clean", action="store_true", help="Wipe --out before building.")
    ap.add_argument("--resume", action="store_true", help="Skip modules already compiled in --out newer than source (never used for final clean-room).")
    ap.add_argument("--roots", nargs="+", required=True, help="Root Lean module names to certify.")
    ap.add_argument("--binding", action="append", default=[], help="JSON object {binding_name, candidate_theorem, target_type}.")
    ap.add_argument("--binding-file", default=None, help="JSON file containing a list of binding objects.")
    ap.add_argument("--referee-module", default="StageAuditCheck", help="Referee check module name.")
    ap.add_argument("--referee-src", default=None, help="Optional existing RefereeIndependentCheck.lean path under --src.")
    ap.add_argument("--max-rss-gb", type=float, default=8.0, help="Live RSS cap in GB (default 8.0).")
    ap.add_argument("--receipt", default=None, help="Optional path to write JSON receipt.")
    ap.add_argument("--timeout-sec", type=float, default=0.0,
                    help="Wall limit per compile / leanchecker process in seconds (default 0: none).")
    ap.add_argument("--fresh-timeout-sec", type=float, default=0.0, help="Wall limit per leanchecker --fresh (default 0: none).")
    ap.add_argument("--fresh-max-rss-gb", type=float, default=None, help="Live RSS cap for --fresh (default: --max-rss-gb).")
    ap.add_argument("--fresh-targets", nargs="*", default=None,
                    help="Modules for leanchecker --fresh (default: every root and the referee module). "
                         "Any other choice gives status PARTIAL_FRESH_CLEAN_ROOM_PASS.")
    ap.add_argument("--fresh-floor", action="store_true",
                    help="Also compile a generated module importing every non-local import of the closure and run "
                         "leanchecker --fresh on it (replays the Mathlib/core part of the environment once).")
    ap.add_argument("--jobs", type=int, default=None,
                    help="DAG-parallel mode with N concurrent Lean processes: compile + per-module leanchecker per "
                         "module, content-addressed resumable receipts in OUT/_receipts (no --base-olean).")
    ap.add_argument("--mem-budget-gb", type=float, default=None,
                    help="--jobs: sum of estimated peaks of running jobs (default 0.6 x physical RAM).")
    ap.add_argument("--min-free-pct", type=float, default=0.0,
                    help="--jobs: launch nothing while system free memory is below this percentage; stop (resumable) "
                         "after --low-mem-grace-sec of it (default 0: off).")
    ap.add_argument("--low-mem-grace-sec", type=float, default=120.0)
    ap.add_argument("--estimates", default=None, help="--jobs: JSON {module: [seconds, peak GB]} for priority and admission.")
    ap.add_argument("--keep-going", action="store_true", help="--jobs: after a failure keep building independent modules.")
    ap.add_argument("--stop-file", default=None, help="--jobs: if this file appears, launch nothing more and stop (default OUT/_STOP).")
    ap.add_argument("--elan-home", default=str(DEFAULT_ELAN_HOME), help="ELAN_HOME holding the stock 4.33.1 toolchain.")
    ap.add_argument("--fc-dir", default=str(FORMAL_CONJECTURES_DIR), help="Formal Conjectures checkout (packages + official modules).")
    args = ap.parse_args()

    FORMAL_CONJECTURES_DIR = Path(args.fc_dir)
    bindings = [json.loads(b) for b in args.binding]
    if args.binding_file:
        bindings.extend(json.loads(Path(args.binding_file).read_text(encoding="utf-8")))
    try:
        receipt = compile_and_certify(
            src_root=Path(args.src),
            root_modules=args.roots,
            out_dir=Path(args.out),
            base_olean_dir=Path(args.base_olean) if args.base_olean else None,
            clean=args.clean,
            check_bindings=bindings,
            referee_module_name=args.referee_module,
            referee_src_path=Path(args.referee_src) if args.referee_src else None,
            max_rss_gb=args.max_rss_gb,
            skip_compiled_in_base=args.skip_base,
            resume=args.resume,
            elan_home=Path(args.elan_home),
            timeout_sec=args.timeout_sec,
            fresh_timeout_sec=args.fresh_timeout_sec,
            fresh_max_rss_gb=args.fresh_max_rss_gb,
            fresh_targets=args.fresh_targets,
            jobs=args.jobs,
            mem_budget_gb=args.mem_budget_gb,
            min_free_pct=args.min_free_pct,
            low_mem_grace_sec=args.low_mem_grace_sec,
            estimates=load_estimates(args.estimates),
            keep_going=args.keep_going,
            stop_file=Path(args.stop_file) if args.stop_file else None,
            fresh_floor=args.fresh_floor,
        )
    except IncompleteRun as e:
        print(json.dumps({"status": "INCOMPLETE_RESUMABLE", **e.args[0]}, indent=2))
        return 3
    if args.receipt:
        rp = Path(args.receipt)
        rp.parent.mkdir(parents=True, exist_ok=True)
        rp.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    summary = {k: receipt[k] for k in ("status", "lean_version", "total_modules_in_closure", "modules_compiled", "axioms", "peak_rss_mb", "elapsed_sec")}
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
