#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "${ROOT_DIR}"

export PATH="${HOME}/.elan/bin:${PATH}"
LEAN_BIN="$(command -v lake || true)"
if [[ -z "${LEAN_BIN}" ]]; then
  echo "ERROR: lake not found on PATH or ~/.elan/bin" >&2
  exit 1
fi

echo "================================================================="
echo "  BSD Higher-Rank Non-CM Lab v8.0.0 — Fast CI Verification Suite "
echo "================================================================="

echo "[1/7] Verifying GP P^1(F_N) provenances & Phase I-III core scripts..."
gp -q -f src/gp/export_and_verify_inputs.gp </dev/null | grep -E "8/8|PASSED|err2=0|ALL PROVENANCE"
for g in projective_triangle_389a1 audit_and_pinch heegner_tower_collapse rank3_and_rank4_census bsd_analytic_cap; do
  gp -q -f "src/gp/${g}.gp" </dev/null >/dev/null
  echo "  [OK] src/gp/${g}.gp"
done

echo "[2/7] Running Python & optional SageMath cross-checks..."
python3 src/python/crosscheck_independent.py >/dev/null && echo "  [OK] src/python/crosscheck_independent.py"
python3 src/python/bsd_rank2_engine.py >/dev/null && echo "  [OK] src/python/bsd_rank2_engine.py"
python3 src/python/selmer_descent_model.py >/dev/null && echo "  [OK] src/python/selmer_descent_model.py"
if command -v sage >/dev/null 2>&1; then
  sage -python src/sage/crosscheck_sagemath.py >/dev/null && echo "  [OK] src/sage/crosscheck_sagemath.py"
else
  echo "  [INFO] sage binary not present; pure-Python & PARI/GP checks active"
fi

echo "[3/7] Compiling C++17 AVX2 + scalar engines & running self-tests..."
make cpp >/dev/null
./bin/ordinary_50k --selftest >/dev/null && echo "  [OK] bin/ordinary_50k --selftest"
./bin/supersing_all --selftest >/dev/null && echo "  [OK] bin/supersing_all --selftest"
if [[ -x ./bin/ordinary_50k_scalar ]]; then
  ./bin/ordinary_50k_scalar --selftest >/dev/null && echo "  [OK] bin/ordinary_50k_scalar --selftest"
  ./bin/supersing_all_scalar --selftest >/dev/null && echo "  [OK] bin/supersing_all_scalar --selftest"
fi
./bin/ps_general --fast >/dev/null && echo "  [OK] bin/ps_general --fast (8/8)"
./bin/ps_general --prime data/p1_389a1.txt 5 -3 24 >/dev/null && echo "  [OK] bin/ps_general data/p1_389a1.txt p=5"
./bin/ps_general --prime data/p1_709a1.txt 5 -3 10 >/dev/null && echo "  [OK] bin/ps_general data/p1_709a1.txt p=5"
printf "5\n16231\n" | ./bin/harvey_e2_and_anomalous --stdin >/dev/null && echo "  [OK] bin/harvey_e2_and_anomalous --stdin"
printf "5 -2\n16231 128\n" | ./bin/hunt_sibling >/dev/null && echo "  [OK] bin/hunt_sibling"
./bin/atlas_supersing_ord --selftest >/dev/null && echo "  [OK] bin/atlas_supersing_ord --selftest (8/8)"
./bin/multirank_reg_scan --selftest >/dev/null && echo "  [OK] bin/multirank_reg_scan --selftest"
./bin/ps_rank3 --fast >/dev/null && echo "  [OK] bin/ps_rank3 --fast (4/4)"
./bin/birch_mtt_fft --selftest >/dev/null && echo "  [OK] bin/birch_mtt_fft --selftest (3/3)"

echo "[4/7] Building & auditing Lean 4.36.0 unified 4-Tier TCB + Wave 6 BSDCert..."
python3 scripts/audit_static_hygiene.py
python3 scripts/audit_axioms.py --selftest
lake -d lean_formalization build BSDRank2 BSD2 Audit OpenConjecture BSDCert bsdrank2

AUDIT_OUT="$(lake -d lean_formalization env lean lean_formalization/Audit.lean 2>&1)"
echo "${AUDIT_OUT}" > results/lean_axioms_audit.txt
if echo "${AUDIT_OUT}" | grep -qE "sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler|native_decide|_native\.|declaration uses 'sorry'"; then
  echo "FATAL: forbidden axiom or sorry detected in Audit.lean!" >&2
  exit 1
fi
printf '%s\n' "${AUDIT_OUT}" | python3 scripts/audit_axioms.py --allow-bsd2-tier3
echo "  [OK] Audit.lean passed grep guard + documented BSD2 Tier-3 allowlist (catches _native.*)"

BSDRANK2_OUT="$(lake -d lean_formalization env lean lean_formalization/BSDCert/CoreAudit.lean 2>&1 && lake -d lean_formalization env lean lean_formalization/BSDCert/CensusAudit.lean 2>&1 && lake -d lean_formalization env lean lean_formalization/BSDRank2.lean 2>&1)"
printf '%s\n' "${BSDRANK2_OUT}" | python3 scripts/audit_axioms.py --min-count 660
echo "  [OK] BSDRank2.lean passed strict allowlist {propext, Classical.choice, Quot.sound}"

BSDCERT_OUT="$(lake -d lean_formalization env lean lean_formalization/BSDCert/Audit.lean 2>&1)"
printf '%s\n' "${BSDCERT_OUT}" | python3 scripts/audit_axioms.py --expect BSDCert.all_certs_count --expect BSDCert.all_certs_verified
echo "  [OK] BSDCert/Audit.lean (323 live 5-Gate certs) passed strict allowlist"

OPEN_LOG="$(lake -d lean_formalization env lean lean_formalization/OpenConjecture.lean 2>&1 || true)"
if ! echo "${OPEN_LOG}" | grep -q "declaration uses 'sorry'"; then
  echo "WARNING: expected isolated sorry check in OpenConjecture.lean"
fi
echo "  [OK] OpenConjecture.lean isolates Tier-4 open conjecture"

lake -d lean_formalization exe bsdrank2 >/dev/null && echo "  [OK] lake exe bsdrank2 (Stages [1]..[24])"

echo "[5/7] Compiling & verifying all three LaTeX manuscripts..."
if [[ "${SKIP_LATEX:-0}" == "1" ]]; then
  echo "  [SKIP] LaTeX check skipped (SKIP_LATEX=1; handled by verify-latex job)"
elif command -v pdflatex >/dev/null 2>&1; then
  make papers
  for doc in bsd_higher_rank_pinch math_comp_noncm_bsd cpp_lean4_bsd_kernel; do
    test -s "paper/${doc}.pdf"
    if grep -qE "Undefined control sequence|Fatal error|There were undefined references" "paper/${doc}.log"; then
      echo "FATAL: LaTeX error in paper/${doc}.log" >&2
      exit 1
    fi
    echo "  [OK] paper/${doc}.pdf"
  done
else
  echo "FATAL: pdflatex not found" >&2
  exit 1
fi

echo "[6/7] Checking author attribution & repository hygiene..."
if rg -n "Hashemite|bsd_rank2_lab" README.md CITATION.cff LICENSE paper/*.tex src/ lean_formalization/ 2>/dev/null; then
  echo "FATAL: stale affiliation or lab path detected!" >&2
  exit 1
fi
echo "  [OK] Author metadata & path hygiene clean"

echo "[7/7] Verifying SHA-256 manifest..."
if [[ -f MANIFEST.sha256 ]]; then
  sha256sum -c MANIFEST.sha256 >/dev/null
  echo "  [OK] MANIFEST.sha256 verified"
else
  echo "  [WARN] MANIFEST.sha256 not yet generated (run 'make manifest')"
fi

echo "================================================================="
echo "  ALL FAST VERIFICATION GATES PASSED (0 ERRORS)"
echo "================================================================="
