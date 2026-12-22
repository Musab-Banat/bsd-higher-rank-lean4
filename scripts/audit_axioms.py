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

# Documented Tier-3 conditional domain axioms declared in BSD2/ (for Audit.lean only).
BSD2_TIER3_AXIOMS: Set[str] = {
    "BSD2.E389",
    "BSD2.K389",
    "BSD2.Kim389",
    "BSD2.excludedSettled389",
    "BSD2.kuriharaBridge_p5",
    "BSD2.kuriharaBridge_p7",
    "BSD2.kuriharaComputed389",
    "BSD2.l3Bridge389",
    "BSD2.manin389",
    "BSD2.ord16231_389",
    "BSD2.ord32667367_389",
    "BSD2.ordLp16231",
    "BSD2.ordReg32667367",
    "BSD2.ordinary50kSettled389",
    "BSD2.ramMult389",
    "BSD2.rank389",
    "BSD2.reg16231_nz",
    "BSD2.reg32667367_nz",
    "BSD2.sha2_389",
    "BSD2.steinWuthrich389",
    "BSD2.supersingBridge_p107",
    "BSD2.surj389",
    "BSD2.unit16231_389",
}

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
    allowed_axioms: Set[str] | None = None,
) -> Tuple[bool, List[str]]:
    allow = allowed_axioms if allowed_axioms is not None else ALLOWED_AXIOMS
    errors: List[str] = []
    if not reports:
        return False, ["No `#print axioms` declarations found in input (fail-closed)."]

    seen: Dict[str, List[str]] = {}
    for thm, axioms in reports:
        seen[thm] = axioms
        disallowed = [a for a in axioms if a not in allow]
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
    parser.add_argument(
        "--allow-bsd2-tier3",
        action="store_true",
        help="Also allow the 23 documented Tier-3 conditional BSD2.* domain axioms (for Audit.lean only).",
    )
    args = parser.parse_args()

    if args.input_file:
        text = pathlib.Path(args.input_file).read_text(encoding="utf-8")
    else:
        text = sys.stdin.read()

    allow = ALLOWED_AXIOMS | (BSD2_TIER3_AXIOMS if args.allow_bsd2_tier3 else set())
    reports = parse_axiom_reports(text)
    ok, errors = audit_reports(
        reports,
        expected_theorems=args.expect or None,
        allowed_axioms=allow,
    )

    if ok:
        scope = "standard + documented BSD2 Tier-3" if args.allow_bsd2_tier3 else f"strictly subsets of {sorted(ALLOWED_AXIOMS)}"
        print(f"PASS: Audited {len(reports)} theorem(s); all use {scope}.")
        return 0

    print("FAIL: Axiom audit failed:", file=sys.stderr)
    for err in errors:
        print(f"  - {err}", file=sys.stderr)
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
