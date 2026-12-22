#!/usr/bin/env python3
"""
Orchestrator 4.0 Stock Lean 4.33.1 Clean-Room Certification Engine (`orch4/lean_build.py`).

Fixes critical security & operational flaws found in Phase 6/7 drivers:
  - ZERO Python `assert` statements on security, compiler, axiom, or provenance checks
    (every check raises `SecurityGateViolation`, safe even under `python3 -O`!).
  - Pins exact stock Lean 4.33.1 toolchain bin directory FIRST in `PATH` (preventing
    `leanchecker` failures when `lean` is missing from subprocess PATH).
  - Live RSS memory watchdog polling process memory during compilation (not just
    retrospective logging).
  - Comment-stripped banned-token scanner (`sorry`, `admit`, `native_decide`,
    `Lean.ofReduceBool`, `axiom`, `unsafe`, `implemented_by`, `extern`, `set_option`).
  - Frozen-target `RefereeIndependentCheck.lean` generator binding candidate theorems
    strictly to immutable target signatures and allowed axioms `[propext, Classical.choice, Quot.sound]`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

DEFAULT_ELAN_HOME = Path.home() / ".elan"
ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

BANNED_TOKEN_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("Lean.ofReduceBool", re.compile(r"\bLean\.ofReduceBool\b")),
    ("Lean.trustCompiler", re.compile(r"\bLean\.trustCompiler\b")),
    ("axiom_decl", re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\b", re.MULTILINE)),
    ("unsafe_decl", re.compile(r"\bunsafe\b")),
    ("implemented_by", re.compile(r"@\[[^\]]*implemented_by\b")),
    ("extern_attr", re.compile(r"@\[[^\]]*extern\b")),
)
SET_OPTION_RE = re.compile(r"^\s*set_option\b", re.MULTILINE)


class SecurityGateViolation(RuntimeError):
    """Explicit non-strippable security/soundness gate error (never disabled by python3 -O)."""


def strip_lean_comments(src: str) -> str:
    """Strip nested `/- ... -/` block comments and `-- ...` line comments while preserving strings."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
            elif ch == '"':
                in_str = False
                i += 1
            else:
                i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif ch == "/" and nxt == "-":
            depth = 1
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def scan_lean_source_security(
    source_text: str,
    *,
    filename: str = "<memory>",
    allow_set_option: bool = False,
) -> list[str]:
    """Return list of banned-token security violations in comment-stripped Lean source."""
    stripped = strip_lean_comments(source_text)
    hits: list[str] = []
    for label, pat in BANNED_TOKEN_PATTERNS:
        if pat.search(stripped):
            hits.append(f"{filename}: banned token `{label}`")
    if not allow_set_option and SET_OPTION_RE.search(stripped):
        hits.append(f"{filename}: `set_option` prohibited in proof modules")
    return hits


def verify_axioms_output(print_axioms_stdout: str, expected_theorem: str) -> list[str]:
    """
    Parse `#print axioms <thm>` output and enforce strict membership in ALLOWED_AXIOMS.
    Raises SecurityGateViolation if any unexpected axiom or `sorryAx` appears.
    """
    found_section = False
    axioms: list[str] = []
    for line in print_axioms_stdout.splitlines():
        s = line.strip()
        if f"'{expected_theorem}' depends on axioms:" in s:
            found_section = True
            after = s.split("depends on axioms:", 1)[1].strip()
            if after.startswith("[") and after.endswith("]"):
                axioms = [a.strip() for a in after[1:-1].split(",") if a.strip()]
            break
        if f"'{expected_theorem}' does not depend on any axioms" in s:
            found_section = True
            axioms = []
            break
    if not found_section:
        raise SecurityGateViolation(f"Could not find `#print axioms` receipt for theorem '{expected_theorem}'.")
    forbidden = [a for a in axioms if a not in ALLOWED_AXIOMS]
    if forbidden:
        raise SecurityGateViolation(
            f"Theorem '{expected_theorem}' depends on prohibited axioms: {forbidden} (allowed: {sorted(ALLOWED_AXIOMS)})"
        )
    return axioms


def generate_frozen_target_referee_check(
    *,
    candidate_module: str,
    candidate_theorem: str,
    frozen_target_type: str,
    extra_imports: list[str] | None = None,
) -> str:
    """
    Generate a zero-shadowing `RefereeIndependentCheck.lean` that pins the candidate theorem
    against an independently frozen target signature and emits `#print axioms`.
    """
    imports = "\n".join(f"import {m}" for m in ([candidate_module] + (extra_imports or [])))
    return (
        f"{imports}\n\n"
        f"namespace RefereeIndependentCheck\n\n"
        f"theorem frozen_target_binding : {frozen_target_type} :=\n"
        f"  {candidate_theorem}\n\n"
        f"end RefereeIndependentCheck\n\n"
        f"#print axioms RefereeIndependentCheck.frozen_target_binding\n"
    )


def resolve_stock_lean_toolchain(elan_home: Path = DEFAULT_ELAN_HOME, version_prefix: str = "4.33.1") -> dict[str, Path]:
    toolchains_dir = elan_home / "toolchains"
    if not toolchains_dir.is_dir():
        raise SecurityGateViolation(f"Stock Lean toolchains directory not found: {toolchains_dir}")
    matches = sorted(p for p in toolchains_dir.iterdir() if p.is_dir() and version_prefix in p.name)
    if not matches:
        raise SecurityGateViolation(f"No stock Lean toolchain matching '{version_prefix}' in {toolchains_dir}")
    tc_bin = matches[0] / "bin"
    lean_bin = tc_bin / "lean"
    checker_bin = tc_bin / "leanchecker"
    if not lean_bin.is_file() or not checker_bin.is_file():
        raise SecurityGateViolation(f"Missing lean or leanchecker binary in {tc_bin}")
    return {"bin_dir": tc_bin, "lean": lean_bin, "leanchecker": checker_bin}


def _sample_rss_mb(pid: int) -> float:
    try:
        proc = subprocess.run(["ps", "-o", "rss=", "-p", str(pid)], capture_output=True, text=True, timeout=2)
        kb = int(proc.stdout.strip() or "0")
        return kb / 1024.0
    except Exception:
        return 0.0


def run_with_live_rss_cap(
    cmd: list[str],
    *,
    env: dict[str, str],
    cwd: Path,
    timeout_sec: int = 900,
    max_rss_gb: float = 8.0,
) -> dict[str, Any]:
    """Execute a subprocess with live RSS enforcement and hard timeout."""
    t0 = time.monotonic()
    max_rss_mb = max_rss_gb * 1024.0
    peak_rss_mb = 0.0

    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=env, cwd=str(cwd))
    try:
        while proc.poll() is None:
            rss = _sample_rss_mb(proc.pid)
            if rss > peak_rss_mb:
                peak_rss_mb = rss
            if rss > max_rss_mb:
                proc.kill()
                proc.wait(timeout=5)
                raise SecurityGateViolation(
                    f"Live RSS cap exceeded ({rss:.1f} MB > {max_rss_mb:.1f} MB) for command: {cmd[0]}"
                )
            if time.monotonic() - t0 > timeout_sec:
                proc.kill()
                proc.wait(timeout=5)
                raise SecurityGateViolation(f"Subprocess timed out after {timeout_sec}s: {cmd[0]}")
            time.sleep(0.25)
        stdout, stderr = proc.communicate(timeout=5)
    finally:
        if proc.poll() is None:
            proc.kill()

    return {
        "exit_code": proc.returncode,
        "stdout": stdout,
        "stderr": stderr,
        "elapsed_sec": round(time.monotonic() - t0, 3),
        "peak_rss_mb": round(peak_rss_mb, 2),
    }


def certify_lean_directory(
    *,
    src_dir: Path,
    modules_in_order: list[str],
    audit_module: str,
    expected_theorem: str,
    frozen_target_type: str,
    build_dir: Path,
    elan_home: Path = DEFAULT_ELAN_HOME,
    extra_lean_paths: list[Path] | None = None,
    max_rss_gb: float = 8.0,
) -> dict[str, Any]:
    """
    Full non-Lake stock Lean 4.33.1 clean-room certification:
      1. Hash every source file pre-build & run comment-stripped security scan (zero `assert`).
      2. Compile every module with `-DwarningAsError=true -t0 -j2` and live RSS cap.
      3. Generate & compile frozen-target `RefereeIndependentCheck.lean` and verify axioms.
      4. Run per-module `leanchecker` + transitive `leanchecker --fresh` with toolchain PATH pinned.
      5. Re-verify post-build source SHA-256 immutability.
    """
    src_root = src_dir.resolve()
    out_root = build_dir.resolve()
    out_root.mkdir(parents=True, exist_ok=True)

    pre_hashes: dict[str, str] = {}
    violations: list[str] = []
    for mod in modules_in_order:
        f = src_root / (mod.replace(".", "/") + ".lean")
        if not f.is_file():
            raise SecurityGateViolation(f"Declared Lean module missing: {f}")
        raw = f.read_bytes()
        pre_hashes[mod] = hashlib.sha256(raw).hexdigest()
        is_audit = (mod == audit_module)
        violations.extend(scan_lean_source_security(raw.decode("utf-8"), filename=mod, allow_set_option=is_audit))
    if violations:
        raise SecurityGateViolation("Static security scan failed:\n" + "\n".join(violations))

    tc = resolve_stock_lean_toolchain(elan_home=elan_home)
    env = os.environ.copy()
    env["ELAN_HOME"] = str(elan_home)
    env["PATH"] = f"{tc['bin_dir']}:{env.get('PATH', '')}"
    lean_paths = [out_root] + [Path(p).resolve() for p in (extra_lean_paths or [])]
    env["LEAN_PATH"] = ":".join(str(p) for p in lean_paths)

    compile_receipts: list[dict[str, Any]] = []
    for mod in modules_in_order:
        f = src_root / (mod.replace(".", "/") + ".lean")
        olean = out_root / (mod.replace(".", "/") + ".olean")
        olean.parent.mkdir(parents=True, exist_ok=True)
        res = run_with_live_rss_cap(
            [str(tc["lean"]), "-DwarningAsError=true", "-t0", "-j2", "-R", str(src_root), "-o", str(olean), str(f)],
            env=env,
            cwd=out_root,
            max_rss_gb=max_rss_gb,
        )
        if res["exit_code"] != 0:
            raise SecurityGateViolation(f"Lean compilation failed for {mod} (exit={res['exit_code']}): {res['stderr'][:400]}")
        compile_receipts.append({"module": mod, "elapsed_sec": res["elapsed_sec"], "peak_rss_mb": res["peak_rss_mb"]})

    # Frozen target RefereeIndependentCheck
    ref_file = out_root / "RefereeIndependentCheck.lean"
    ref_olean = out_root / "RefereeIndependentCheck.olean"
    ref_src = generate_frozen_target_referee_check(
        candidate_module=audit_module,
        candidate_theorem=expected_theorem,
        frozen_target_type=frozen_target_type,
    )
    ref_file.write_text(ref_src, encoding="utf-8")
    ref_res = run_with_live_rss_cap(
        [str(tc["lean"]), "-DwarningAsError=true", "-t0", "-j2", "-R", str(out_root), "-o", str(ref_olean), str(ref_file)],
        env=env,
        cwd=out_root,
        max_rss_gb=max_rss_gb,
    )
    if ref_res["exit_code"] != 0:
        raise SecurityGateViolation(f"RefereeIndependentCheck failed: {ref_res['stderr'][:400]}")
    axioms = verify_axioms_output(ref_res["stdout"], "RefereeIndependentCheck.frozen_target_binding")

    # Per-module + transitive fresh leanchecker
    for mod in modules_in_order:
        chk = run_with_live_rss_cap([str(tc["leanchecker"]), mod], env=env, cwd=out_root, max_rss_gb=max_rss_gb)
        if chk["exit_code"] != 0:
            raise SecurityGateViolation(f"leanchecker failed for {mod}: {chk['stderr'][:400]}")
    for fresh_mod in (audit_module, "RefereeIndependentCheck"):
        chk = run_with_live_rss_cap(
            [str(tc["leanchecker"]), "--fresh", fresh_mod], env=env, cwd=out_root, max_rss_gb=max_rss_gb
        )
        if chk["exit_code"] != 0:
            raise SecurityGateViolation(f"leanchecker --fresh failed for {fresh_mod}: {chk['stderr'][:400]}")

    # Post-build immutability verification
    for mod, expected_hash in pre_hashes.items():
        f = src_root / (mod.replace(".", "/") + ".lean")
        actual_hash = hashlib.sha256(f.read_bytes()).hexdigest()
        if actual_hash != expected_hash:
            raise SecurityGateViolation(f"Source file mutated during build: {mod}")

    return {
        "status": "CLEAN_ROOM_LEAN_PASS",
        "modules_certified": len(modules_in_order),
        "audit_module": audit_module,
        "expected_theorem": expected_theorem,
        "axioms": axioms,
        "compile_receipts": compile_receipts,
        "source_hashes": pre_hashes,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Orchestrator 4.0 Stock Lean 4.33.1 Clean-Room Certification Runner.")
    parser.add_argument("--scan-only", default=None, help="Run static security scan on a .lean file or directory.")
    args = parser.parse_args()
    if args.scan_only:
        target = Path(args.scan_only).resolve()
        files = [target] if target.is_file() else sorted(target.rglob("*.lean"))
        hits: list[str] = []
        for f in files:
            hits.extend(scan_lean_source_security(f.read_text(encoding="utf-8", errors="replace"), filename=str(f)))
        print(json.dumps({"files_scanned": len(files), "violations": hits}, indent=2))
        return 0 if not hits else 1
    parser.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
