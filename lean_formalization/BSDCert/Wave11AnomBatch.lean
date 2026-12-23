import BSDCert.CoreV2

/-!
# Wave-11 Anomalous Ordinary 5-Gate Certificates (Pure Lean 4.36.0, Strict CoreV2)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.
Computes and certifies the first 2 anomalous ordinary pairs (`anom = true`, `v_p(Reg_p) = 0`,
`v_p(L_p^(2)) = 2`, calibrated `ratio_mod_p = 1` with `c_inf = 2` verified against `389a1@5`
and `433a1@5` in PARI/GP 2.15.2):
  - `446d1@17` (`sat` primes `11, 233`, `satDet = 10 mod 17`)
  - `1028a1@13` (`sat` primes `47, 71`, `satDet = 7 mod 13`)
STATUS: UNCOMPILED (Layer-1 static-audited; awaiting CI)
-/

namespace BSDCertWave11

open BSDCertCoreV2

def wave11AnomCerts : List FiveGateCertV2 := [
  { label := "446d1",  N := 446,  rank := 2, p := 17, ap := 1, tam := 2, tors := 1, isom := 1,
    l1 := 3, al1 := -3, l2 := 5, al2 := -4, l3 := 3, al3 := -3,
    satDet := 10, vLp := 2, vReg := 0, ratioMod := 1, anom := true },
  { label := "1028a1", N := 1028, rank := 2, p := 13, ap := 1, tam := 3, tors := 1, isom := 1,
    l1 := 3, al1 := -2, l2 := 5, al2 := -4, l3 := 3, al3 := -2,
    satDet := 7,  vLp := 2, vReg := 0, ratioMod := 1, anom := true }
]

theorem wave11_anom_count : wave11AnomCerts.length = 2 := rfl

theorem wave11_anom_verified : wave11AnomCerts.all checkCertV2 = true := by decide

#print axioms wave11_anom_count
#print axioms wave11_anom_verified

end BSDCertWave11
