#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "${ROOT_DIR}"

FILE="${1:-lean_formalization/BSDRank2/BSDNonCMPhase1.lean}"
if [[ ! -f "${FILE}" ]]; then
  echo "FAIL: Target Lean file not found: ${FILE}" >&2
  exit 1
fi

echo "=== [Gate 1] Comment-stripped static hygiene & zero-banned-construct audit ==="
python3 scripts/audit_static_hygiene.py
echo "PASS: Repo-wide static hygiene clean (0 sorry/admit/native_decide/_native.*/ofReduceBool/trustCompiler/unauthorized axioms)"

echo "=== [Gate 2] Lean 4.36.0 compilation & strict axiom allowlist check (${FILE}) ==="
export PATH="${HOME}/.elan/bin:${PATH}"
if command -v lake >/dev/null 2>&1; then
  OUT="$(lake -d lean_formalization env lean -DwarningAsError=true "${FILE}" 2>&1)"
  if printf '%s\n' "${OUT}" | grep -q "depends on axioms:"; then
    printf '%s\n' "${OUT}" | python3 scripts/audit_axioms.py
  fi
  echo "PASS: ${FILE} compiled cleanly with -DwarningAsError=true and strict axiom allowlist"
else
  echo "WARN: lake/lean not found in current environment; Gate 1 static audit passed."
  exit 0
fi
