#!/usr/bin/env python3
"""Unified pre-push integrity gate for Musab-Banat/bsd-higher-rank-lean4.

Runs:
  1. Strict MANIFEST.sha256 digest verification (all listed files present & exact SHA-256).
  2. Full Layer-1 Lean static hygiene gate (`scripts/audit_static_hygiene.py`):
     0 banned constructs, 0 orphan .lean files, 93/93 strict modules, 666/666 unique
     audit `#print axioms`, acyclic import DAG, 0 Tier-3/4 leaks, 13-col RESEARCH_CLAIMS.csv.
  3. Guard self-tests (`scripts/audit_static_hygiene.py --selftest`, unless `--skip-selftest`).
"""
from __future__ import annotations

import hashlib
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
MANIFEST = ROOT / "MANIFEST.sha256"
HYGIENE_SCRIPT = ROOT / "scripts" / "audit_static_hygiene.py"


def check_manifest() -> int:
    if not MANIFEST.is_file():
        sys.exit(f"FAIL: missing {MANIFEST}")
    count = 0
    for idx, ln in enumerate(MANIFEST.read_text(encoding="utf-8").splitlines(), 1):
        if not ln.strip():
            continue
        m = re.fullmatch(r"([0-9a-f]{64})  (.+)", ln)
        if not m:
            sys.exit(f"FAIL: malformed line {idx} in MANIFEST.sha256: {ln!r}")
        exp, rel = m.groups()
        p = ROOT / rel
        if not p.is_file():
            sys.exit(f"FAIL: missing file listed in MANIFEST.sha256: {rel}")
        got = hashlib.sha256(p.read_bytes()).hexdigest()
        if got != exp:
            sys.exit(f"FAIL: SHA256 mismatch on {rel}")
        count += 1
    print(f"[OK] MANIFEST.sha256: {count}/{count} digests match exactly.")
    return count


def run_hygiene(skip_selftest: bool) -> None:
    if not HYGIENE_SCRIPT.is_file():
        sys.exit(f"FAIL: missing {HYGIENE_SCRIPT}")
    subprocess.run([sys.executable, str(HYGIENE_SCRIPT)], cwd=ROOT, check=True)
    if not skip_selftest:
        subprocess.run([sys.executable, str(HYGIENE_SCRIPT), "--selftest"], cwd=ROOT, check=True)


def main(argv: list[str] | None = None) -> None:
    args = set(sys.argv[1:] if argv is None else argv)
    check_manifest()
    run_hygiene(skip_selftest="--skip-selftest" in args)
    print("PRE_PUSH_AUDIT PASS (bsd-higher-rank-lean4).")


if __name__ == "__main__":
    main()
