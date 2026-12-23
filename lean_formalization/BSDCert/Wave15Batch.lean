import BSDCert.CoreV2

/-!
# Wave-15 Ordinary 5-Gate Certificates Across N = 718–944 (Pure Lean 4.36.0)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.
Certifies 5 new ordinary pairs (`351 -> 356` total certificates) across `718b1`, `794a1`,
`817a1`, `916c1`, and `944e1` calibrated in PARI/GP 2.15.2:
  - `718b1@19` (`sat` primes `29, 349`, `satDet = 13 mod 19`)
  - `794a1@19` (`sat` primes `283, 641`, `satDet = 3 mod 19`)
  - `817a1@23` (`sat` primes `37, 149`, `satDet = 2 mod 23`)
  - `916c1@17` (`sat` primes `83, 167`, `satDet = 2 mod 17`)
  - `944e1@17` (`sat` primes `43, 71`, `satDet = 2 mod 17`)
STATUS: UNCOMPILED (Layer-1 static-audited; awaiting CI)
-/

namespace BSDCertWave15

open BSDCertCoreV2

def wave15Certs : List FiveGateCertV2 := [
  { label := "718b1", N := 718, rank := 2, p := 19, ap := -7, tam := 2, tors := 1, isom := 1,
    l1 := 5, al1 := -3, l2 := 3, al2 := -2, l3 := 3, al3 := -2,
    satDet := 13, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "794a1", N := 794, rank := 2, p := 19, ap := -6, tam := 2, tors := 1, isom := 1,
    l1 := 5, al1 := -4, l2 := 3, al2 := -2, l3 := 3, al3 := -2,
    satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "817a1", N := 817, rank := 2, p := 23, ap := 3, tam := 2, tors := 1, isom := 1,
    l1 := 3, al1 := -2, l2 := 11, al2 := -5, l3 := 3, al3 := -2,
    satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "916c1", N := 916, rank := 2, p := 17, ap := -7, tam := 3, tors := 1, isom := 1,
    l1 := 3, al1 := -3, l2 := 11, al2 := -3, l3 := 3, al3 := -3,
    satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "944e1", N := 944, rank := 2, p := 17, ap := -2, tam := 4, tors := 1, isom := 1,
    l1 := 3, al1 := -3, l2 := 7, al2 := -3, l3 := 3, al3 := -3,
    satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false }
]

theorem wave15_count : wave15Certs.length = 5 := rfl

theorem wave15_verified : wave15Certs.all checkCertV2 = true := by decide

#print axioms wave15_count
#print axioms wave15_verified

end BSDCertWave15
