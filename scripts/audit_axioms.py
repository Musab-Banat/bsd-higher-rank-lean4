#!/usr/bin/env python3
"""CI Axiom Audit for Lean 4.36.0 `#print axioms` output.

Parses Lean `#print axioms` output from a file path or stdin and FAILS unless:
  1. At least one theorem axiom report is found.
  2. Every theorem uses strictly a subset of:
       {propext, Classical.choice, Quot.sound}
  3. No forbidden axioms appear, including `sorryAx`, `Lean.ofReduceBool`,
     `Lean.trustCompiler`, and Lean 4.35+ `*.native_decide.ax_*` axioms.

Exit code: 0 on PASS, 1 on FAIL.
"""

from __future__ import annotations

import argparse
import pathlib
import re
import sys
from typing import Dict, List, Set, Tuple

ALLOWED_AXIOMS: Set[str] = {"propext", "Classical.choice", "Quot.sound"}

DEPENDS_RE = re.compile(
    r"^'([^']+)'\s+depends on axioms:\s*\[(.*?)\]\s*$"
)
NO_AXIOMS_RE = re.compile(
    r"^'([^']+)'\s+does not depend on any axioms\s*$"
)
NATIVE_DECIDE_RE = re.compile(r"(?:native_decide|\.ax_)")


def parse_axiom_reports(text: str) -> List[Tuple[str, List[str]]]:
    """Parse Lean `#print axioms` lines (including multiline axiom lists)."""
    normalized_lines: List[str] = []
    buf = ""
    in_brackets = False
    for raw_line in text.splitlines():
        line = raw_line.strip()
        if not in_brackets:
            if "depends on axioms:" in line and "[" in line and "]" not in line:
                buf = line
                in_brackets = True
            else:
                normalized_lines.append(line)
        else:
            buf += " " + line
            if "]" in line:
                normalized_lines.append(buf)
                buf = ""
                in_brackets = False
    if buf:
        normalized_lines.append(buf)

    reports: List[Tuple[str, List[str]]] = []
    for line in normalized_lines:
        m = DEPENDS_RE.match(line)
        if m:
            thm = m.group(1).strip()
            raw_list = m.group(2).strip()
            axioms = [a.strip() for a in raw_list.split(",") if a.strip()] if raw_list else []
            reports.append((thm, axioms))
            continue
        m_none = NO_AXIOMS_RE.match(line)
        if m_none:
            reports.append((m_none.group(1).strip(), []))
    return reports


def audit_reports(
    reports: List[Tuple[str, List[str]]],
    expected_theorems: List[str] | None = None,
) -> Tuple[bool, List[str]]:
    errors: List[str] = []
    if not reports:
        return False, ["No `#print axioms` declarations found in input (fail-closed)."]

    seen: Dict[str, List[str]] = {}
    for thm, axioms in reports:
        seen[thm] = axioms
        disallowed = [a for a in axioms if a not in ALLOWED_AXIOMS]
        if disallowed:
            native_hits = [a for a in disallowed if NATIVE_DECIDE_RE.search(a)]
            detail = f"disallowed axioms {disallowed}"
            if native_hits:
                detail += f" (detected native_decide/ax_* axiom(s): {native_hits})"
            errors.append(f"{thm}: {detail}")

    if expected_theorems:
        for req in expected_theorems:
            if req not in seen:
                errors.append(f"Missing expected theorem in axiom output: {req}")

    return (len(errors) == 0), errors


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Audit Lean 4 `#print axioms` output against allowed standard axioms."
    )
    parser.add_argument(
        "input_file",
        nargs="?",
        help="Path to file containing Lean `#print axioms` output (reads stdin if omitted).",
    )
    parser.add_argument(
        "--expect",
        action="append",
        default=[],
        help="Theorem name that must appear in the `#print axioms` output (repeatable).",
    )
    args = parser.parse_args()

    if args.input_file:
        text = pathlib.Path(args.input_file).read_text(encoding="utf-8")
    else:
        text = sys.stdin.read()

    reports = parse_axiom_reports(text)
    ok, errors = audit_reports(reports, expected_theorems=args.expect or None)

    if ok:
        print(f"PASS: Audited {len(reports)} theorem(s); all use strictly subsets of {sorted(ALLOWED_AXIOMS)}.")
        return 0

    print("FAIL: Axiom audit failed:", file=sys.stderr)
    for err in errors:
        print(f"  - {err}", file=sys.stderr)
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
