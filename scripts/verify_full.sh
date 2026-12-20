#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "${ROOT_DIR}"

echo "================================================================="
echo "  BSD Higher-Rank Non-CM Lab v6.0.0 — Full Extended Suite        "
echo "================================================================="

bash scripts/verify_fast.sh

echo "[EXT 1/3] Running extended GP mathematical & deep non-CM scripts..."
for g in \
  nontrivial_sha_and_rank3 \
  shadow_lines_and_census \
  large_scale_multirank_census \
  regulator_sweep_389a1 \
  verify_32667367 \
  kolyvagin_point_d7_p5 \
  kolyvagin_multicurve \
  higher_gz_twist7 \
  compare_433a1 \
  excluded_primes
do
  gp -q -f "src/gp/${g}.gp" </dev/null >/dev/null
  echo "  [OK] src/gp/${g}.gp"
done

echo "[EXT 2/3] Running Harvey e_2 <= 3,000 PARI cross-check & full ps_general + ps_rank3..."
./bin/harvey_e2_and_anomalous --verify-3000 >/dev/null && echo "  [OK] bin/harvey_e2_and_anomalous --verify-3000 (419 primes)"
./bin/ps_general >/dev/null && echo "  [OK] bin/ps_general full self-suite (incl. 997c1@811)"
./bin/ps_rank3 >/dev/null && echo "  [OK] bin/ps_rank3 full suite (5/5 incl. 5077a1@661)"

echo "[EXT 3/3] Running 1-pass Pollack-Stevens verification on settled atlas pairs..."
./bin/ps_general --prime data/p1_571b1.txt 4211 -105 15509113 >/dev/null && echo "  [OK] 571b1 @ p=4211"
./bin/ps_general --prime data/p1_563a1.txt 4723 70 22117809 >/dev/null && echo "  [OK] 563a1 @ p=4723"
./bin/ps_general --prime data/p1_433a1.txt 78467 -424 4880961268 >/dev/null && echo "  [OK] 433a1 @ p=78467"
./bin/ps_general --prime data/p1_643a1.txt 91513 226 1238536942 >/dev/null && echo "  [OK] 643a1 @ p=91513"

echo "================================================================="
echo "  EXTENDED VERIFICATION SUITE COMPLETE"
echo "================================================================="
