import BSDCert.CoreV2

/-!
# Wave-18 Ordinary 5-Gate Certificates Across N = 2215–2458 at p = 5, 7 (Pure Lean 4.36.0)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.
Certifies **34** brand-new unique ordinary rank-2 pairs (`366 -> 400` total
certificates), deduplicated against all prior Waves 1–17, mined in PARI/GP 2.15.4 (`prec = 3`,
strict `checkCertV2` odd-step primality, Hasse, coprimality, and `sat` determinant guards).

Honesty Gate: «لم أثبت المسألة» — Conditional on non-CM Iwasawa/p-adic BSD + a priori Sha finiteness
and `Reg_p != 0` + external PARI/GP `ellpadicL`/`ellpadicregulator` values.
-/

namespace BSDCertWave18

open BSDCertCoreV2

def wave18Certs : List FiveGateCertV2 := [
  { label := "2215a1", N := 2215, rank := 2, p := 7, ap := -4, tam := 4, tors := 1, isom := 1,
    l1 := 2, al1 := -2, l2 := 3, al2 := -3, l3 := 3, al3 := -3,
    satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2224f1", N := 2224, rank := 2, p := 5, ap := -1, tam := 4, tors := 1, isom := 1,
    l1 := 3, al1 := -2, l2 := 7, al2 := -3, l3 := 3, al3 := -2,
    satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2224f1", N := 2224, rank := 2, p := 7, ap := -3, tam := 4, tors := 1, isom := 1,
    l1 := 3, al1 := -2, l2 := 5, al2 := -1, l3 := 3, al3 := -2,
    satDet := 6, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2251a1", N := 2251, rank := 2, p := 5, ap := -3, tam := 1, tors := 1, isom := 1,
    l1 := 11, al1 := 1, l2 := 2, al2 := -2, l3 := 17, al3 := -6,
    satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2253a1", N := 2253, rank := 2, p := 5, ap := -2, tam := 1, tors := 1, isom := 1,
    l1 := 2, al1 := -1, l2 := 7, al2 := -3, l3 := 2, al3 := -1,
    satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2253a1", N := 2253, rank := 2, p := 7, ap := -3, tam := 1, tors := 1, isom := 1,
    l1 := 5, al1 := -2, l2 := 11, al2 := -2, l3 := 5, al3 := -2,
    satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2259a1", N := 2259, rank := 2, p := 5, ap := -1, tam := 4, tors := 1, isom := 1,
    l1 := 11, al1 := -6, l2 := 13, al2 := -6, l3 := 23, al3 := 7,
    satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2259a1", N := 2259, rank := 2, p := 7, ap := -5, tam := 4, tors := 1, isom := 1,
    l1 := 11, al1 := -6, l2 := 5, al2 := -1, l3 := 5, al3 := -1,
    satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2259b1", N := 2259, rank := 2, p := 7, ap := -1, tam := 4, tors := 1, isom := 1,
    l1 := 2, al1 := -2, l2 := 13, al2 := -2, l3 := 5, al3 := -3,
    satDet := 6, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2265b1", N := 2265, rank := 2, p := 7, ap := -5, tam := 10, tors := 1, isom := 1,
    l1 := 2, al1 := -2, l2 := 17, al2 := -4, l3 := 17, al3 := -4,
    satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2271c1", N := 2271, rank := 2, p := 5, ap := -2, tam := 4, tors := 1, isom := 1,
    l1 := 31, al1 := -4, l2 := 2, al2 := -2, l3 := 37, al3 := 6,
    satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2271c1", N := 2271, rank := 2, p := 7, ap := -5, tam := 4, tors := 1, isom := 1,
    l1 := 2, al1 := -2, l2 := 11, al2 := -5, l3 := 5, al3 := -2,
    satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2282a1", N := 2282, rank := 2, p := 5, ap := -3, tam := 2, tors := 1, isom := 1,
    l1 := 3, al1 := -2, l2 := 17, al2 := -3, l3 := 3, al3 := -2,
    satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2284a1", N := 2284, rank := 2, p := 5, ap := -2, tam := 3, tors := 1, isom := 1,
    l1 := 3, al1 := -2, l2 := 7, al2 := -2, l3 := 3, al3 := -2,
    satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2299b1", N := 2299, rank := 2, p := 5, ap := -3, tam := 4, tors := 1, isom := 1,
    l1 := 3, al1 := -3, l2 := 2, al2 := -2, l3 := 3, al3 := -3,
    satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2299b1", N := 2299, rank := 2, p := 7, ap := -2, tam := 4, tors := 1, isom := 1,
    l1 := 2, al1 := -2, l2 := 3, al2 := -3, l3 := 3, al3 := -3,
    satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2343c1", N := 2343, rank := 2, p := 5, ap := -3, tam := 2, tors := 1, isom := 1,
    l1 := 17, al1 := 1, l2 := 2, al2 := -2, l3 := 17, al3 := 1,
    satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2343c1", N := 2343, rank := 2, p := 7, ap := -3, tam := 2, tors := 1, isom := 1,
    l1 := 2, al1 := -2, l2 := 19, al2 := -6, l3 := 5, al3 := -3,
    satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2384a1", N := 2384, rank := 2, p := 7, ap := -4, tam := 4, tors := 1, isom := 1,
    l1 := 5, al1 := -4, l2 := 11, al2 := -2, l3 := 5, al3 := -4,
    satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2388a1", N := 2388, rank := 2, p := 5, ap := -3, tam := 6, tors := 1, isom := 1,
    l1 := 7, al1 := -4, l2 := 13, al2 := -1, l3 := 7, al3 := -4,
    satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2405b1", N := 2405, rank := 2, p := 7, ap := -1, tam := 4, tors := 1, isom := 1,
    l1 := 2, al1 := -2, l2 := 19, al2 := -6, l3 := 3, al3 := -1,
    satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2409d1", N := 2409, rank := 2, p := 5, ap := -3, tam := 14, tors := 1, isom := 1,
    l1 := 7, al1 := -4, l2 := 2, al2 := -2, l3 := 7, al3 := -4,
    satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2424d1", N := 2424, rank := 2, p := 5, ap := -3, tam := 8, tors := 1, isom := 1,
    l1 := 7, al1 := -4, l2 := 17, al2 := -3, l3 := 7, al3 := -4,
    satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2429c1", N := 2429, rank := 2, p := 5, ap := -3, tam := 1, tors := 1, isom := 1,
    l1 := 2, al1 := -1, l2 := 17, al2 := -3, l3 := 2, al3 := -1,
    satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2432d1", N := 2432, rank := 2, p := 5, ap := -2, tam := 4, tors := 1, isom := 1,
    l1 := 11, al1 := -6, l2 := 3, al2 := -1, l3 := 13, al3 := 3,
    satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2432d1", N := 2432, rank := 2, p := 7, ap := -5, tam := 4, tors := 1, isom := 1,
    l1 := 3, al1 := -1, l2 := 31, al2 := -4, l3 := 3, al3 := -1,
    satDet := 5, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2433a1", N := 2433, rank := 2, p := 7, ap := -4, tam := 8, tors := 1, isom := 1,
    l1 := 2, al1 := -2, l2 := 17, al2 := -4, l3 := 5, al3 := -3,
    satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2439a1", N := 2439, rank := 2, p := 5, ap := -2, tam := 4, tors := 1, isom := 1,
    l1 := 7, al1 := -1, l2 := 2, al2 := -2, l3 := 7, al3 := -1,
    satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2439a1", N := 2439, rank := 2, p := 7, ap := -1, tam := 4, tors := 1, isom := 1,
    l1 := 2, al1 := -2, l2 := 19, al2 := -8, l3 := 5, al3 := -2,
    satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2445a1", N := 2445, rank := 2, p := 7, ap := -4, tam := 4, tors := 1, isom := 1,
    l1 := 2, al1 := -2, l2 := 17, al2 := -4, l3 := 13, al3 := -6,
    satDet := 6, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2446a1", N := 2446, rank := 2, p := 5, ap := -2, tam := 2, tors := 1, isom := 1,
    l1 := 3, al1 := -2, l2 := 23, al2 := -9, l3 := 3, al3 := -2,
    satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2451d1", N := 2451, rank := 2, p := 7, ap := -2, tam := 12, tors := 1, isom := 1,
    l1 := 2, al1 := -2, l2 := 11, al2 := -5, l3 := 31, al3 := -3,
    satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2455a1", N := 2455, rank := 2, p := 7, ap := -4, tam := 2, tors := 1, isom := 1,
    l1 := 11, al1 := -1, l2 := 3, al2 := -3, l3 := 3, al3 := -3,
    satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2458a1", N := 2458, rank := 2, p := 5, ap := -3, tam := 2, tors := 1, isom := 1,
    l1 := 19, al1 := -2, l2 := 7, al2 := -3, l3 := 43, al3 := 7,
    satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false }
]

theorem wave18_count : wave18Certs.length = 34 := rfl

theorem wave18_verified : wave18Certs.all checkCertV2 = true := by decide

#print axioms wave18_count
#print axioms wave18_verified

end BSDCertWave18
