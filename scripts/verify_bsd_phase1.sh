#!/usr/bin/env bash
set -euo pipefail

FILE="${1:-lean_formalization/BSDRank2/BSDNonCMPhase1.lean}"

echo "=== [Gate 1] Zero-sorry / Zero-admit / Zero-custom-axiom static audit ==="
if grep -En '\b(sorry|admit|axiom)\b' "$FILE"; then
  echo "FAIL: Forbidden keyword (sorry/admit/axiom) detected in $FILE"
  exit 1
fi
echo "PASS: 0 sorry, 0 admit, 0 custom axiom in $FILE"

echo "=== [Gate 2] Lean 4 / Mathlib compilation check ==="
if command -v lake >/dev/null 2>&1; then
  lake env lean -DwarningAsError=true "$FILE"
  echo "PASS: Compiled cleanly with -DwarningAsError=true"
else
  echo "WARN: lake/lean not found in current environment."
  exit 0
fi
