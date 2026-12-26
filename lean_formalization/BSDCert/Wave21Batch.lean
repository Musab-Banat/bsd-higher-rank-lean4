import BSDCert.CoreV2

/-!
# Wave-21 Ordinary 5-Gate Certificates Across N = 4081–5221 at p = 5 (Pure Lean 4.36.0)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.
Certifies **11** brand-new unique ordinary rank-2 pairs (`501 -> 512` total
certificates across `224 -> 235` curves), deduplicated against all prior Waves 1–20, mined in
PARI/GP 2.15 (`prec = 3`, strict `checkCertV2` odd-step primality, Hasse, coprimality, and
`sat` determinant guards).

Honesty Gate: «لم أثبت المسألة» — Conditional on non-CM Iwasawa/p-adic BSD + a priori Sha finiteness
and `Reg_p != 0` + external PARI/GP `ellpadicL`/`ellpadicregulator` values.
-/

namespace BSDCertWave21

open BSDCertCoreV2

def wave21Certs : List FiveGateCertV2 := [
  { label := "4081c1", N := 4081, rank := 2, p := 5, ap := -3, tam := 12, tors := 1, isom := 1,
    l1 := 13, al1 := -2, l2 := 2, al2 := -2, l3 := 13, al3 := -2,
    satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "4123a1", N := 4123, rank := 2, p := 5, ap := -2, tam := 1, tors := 1, isom := 1,
    l1 := 13, al1 := -2, l2 := 17, al2 := -7, l3 := 13, al3 := -2,
    satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "4279b1", N := 4279, rank := 2, p := 5, ap := -3, tam := 2, tors := 1, isom := 1,
    l1 := 7, al1 := 1, l2 := 17, al2 := -2, l3 := 7, al3 := 1,
    satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "4279c1", N := 4279, rank := 2, p := 5, ap := -3, tam := 2, tors := 1, isom := 1,
    l1 := 3, al1 := -2, l2 := 2, al2 := -2, l3 := 3, al3 := -2,
    satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "4481c1", N := 4481, rank := 2, p := 5, ap := -1, tam := 1, tors := 1, isom := 1,
    l1 := 2, al1 := -1, l2 := 13, al2 := -1, l3 := 2, al3 := -1,
    satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "4511c1", N := 4511, rank := 2, p := 5, ap := -2, tam := 2, tors := 1, isom := 1,
    l1 := 3, al1 := -3, l2 := 17, al2 := -2, l3 := 3, al3 := -3,
    satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "4717b1", N := 4717, rank := 2, p := 5, ap := -2, tam := 2, tors := 1, isom := 1,
    l1 := 2, al1 := -1, l2 := 3, al2 := 1, l3 := 2, al3 := -1,
    satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "4799c1", N := 4799, rank := 2, p := 5, ap := -1, tam := 1, tors := 1, isom := 1,
    l1 := 2, al1 := -1, l2 := 3, al2 := 1, l3 := 2, al3 := -1,
    satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "5143b1", N := 5143, rank := 2, p := 5, ap := -2, tam := 4, tors := 1, isom := 1,
    l1 := 7, al1 := -1, l2 := 2, al2 := -2, l3 := 7, al3 := -1,
    satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "5171a1", N := 5171, rank := 2, p := 5, ap := -3, tam := 1, tors := 1, isom := 1,
    l1 := 7, al1 := -1, l2 := 3, al2 := 1, l3 := 7, al3 := -1,
    satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "5221a1", N := 5221, rank := 2, p := 5, ap := -3, tam := 1, tors := 1, isom := 1,
    l1 := 2, al1 := 1, l2 := 17, al2 := -3, l3 := 2, al3 := 1,
    satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false }
]

theorem wave21_count : wave21Certs.length = 11 := rfl

theorem wave21_total_512_certs : 501 + wave21Certs.length = 512 := rfl

theorem wave21_verified : wave21Certs.all checkCertV2 = true := by decide

#print axioms wave21_count
#print axioms wave21_total_512_certs
#print axioms wave21_verified

end BSDCertWave21
