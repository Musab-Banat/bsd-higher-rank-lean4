#!/usr/bin/env python3
"""Pre-push integrity audit for Musab-Banat/bsd-higher-rank-lean4.

Checks:
  1. MANIFEST.sha256 strict digest verification (all listed files present and matching).
  2. Comment-stripped Layer-1 banned-token check across lean_formalization/**/*.lean
     (explicitly excluding OpenConjecture.lean, which isolates the single open sorry).
"""
from __future__ import annotations

import hashlib
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
MANIFEST = ROOT / "MANIFEST.sha256"
BANNED_RE = re.compile(
    r"\b(?:sorry|admit|sorryAx|native_decide|bv_decide|ofReduceBool|trustCompiler|unsafe|partial|implemented_by|extern)\b|_native\."
)


def strip_comments(src: str) -> str:
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            if src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def main() -> None:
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

    lean_files = sorted(
        p for p in (ROOT / "lean_formalization").rglob("*.lean") if p.name != "OpenConjecture.lean"
    )
    hits = []
    for lf in lean_files:
        clean = re.sub(r"#print\s+axioms\b", "", strip_comments(lf.read_text(encoding="utf-8")))
        m = BANNED_RE.search(clean)
        if m:
            hits.append((lf.relative_to(ROOT).as_posix(), m.group(0)))
    if hits:
        sys.exit(f"FAIL: banned token(s) detected: {hits[:10]}")
    print(f"[OK] Layer-1 static scan: {len(lean_files)}/{len(lean_files)} Lean files clean (OpenConjecture.lean isolated).")
    print("PRE_PUSH_AUDIT PASS (bsd-higher-rank-lean4).")


if __name__ == "__main__":
    main()
