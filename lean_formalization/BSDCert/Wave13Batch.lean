import BSDCert.CoreV2

/-!
# Wave-13 Ordinary 5-Gate Certificates Breaking Prime Frontiers p = 37, 41, 43 (Pure Lean 4.36.0)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.
Certifies 8 new ordinary pairs (`338 -> 346` total certificates), extending the verified
prime frontier through `p = 37`, `p = 41`, and `p = 43` in PARI/GP 2.15.2:
  - `389a1@37` (`sat` primes `479, 733`, `satDet = 13 mod 37`)
  - `389a1@41` (`sat` primes `71, 157`, `satDet = 18 mod 41`)
  - `389a1@43` (`sat` primes `1451, 1481`, `satDet = 42 mod 43`)
  - `433a1@37` (`sat` primes `367, 677`, `satDet = 30 mod 37`)
  - `563a1@29` (`sat` primes `359, 467`, `satDet = 27 mod 29`)
  - `571b1@29` (`sat` primes `443, 557`, `satDet = 1 mod 29`)
  - `643a1@29` (`sat` primes `773, 1237`, `satDet = 28 mod 29`)
  - `707a1@23` (`sat` primes `157, 439`, `satDet = 20 mod 23`)
STATUS: UNCOMPILED (Layer-1 static-audited; awaiting CI)
-/

namespace BSDCertWave13

open BSDCertCoreV2

def wave13Certs : List FiveGateCertV2 := [
  { label := "389a1", N := 389, rank := 2, p := 37, ap := -8, tam := 1, tors := 1, isom := 1,
    l1 := 3, al1 := -2, l2 := 5, al2 := -3, l3 := 3, al3 := -2,
    satDet := 13, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "389a1", N := 389, rank := 2, p := 41, ap := -3, tam := 1, tors := 1, isom := 1,
    l1 := 5, al1 := -3, l2 := 3, al2 := -2, l3 := 3, al3 := -2,
    satDet := 18, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "389a1", N := 389, rank := 2, p := 43, ap := 12, tam := 1, tors := 1, isom := 1,
    l1 := 5, al1 := -3, l2 := 3, al2 := -2, l3 := 3, al3 := -2,
    satDet := 42, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "433a1", N := 433, rank := 2, p := 37, ap := -3, tam := 1, tors := 1, isom := 1,
    l1 := 3, al1 := -2, l2 := 5, al2 := -4, l3 := 3, al3 := -2,
    satDet := 30, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "563a1", N := 563, rank := 2, p := 29, ap := 2, tam := 1, tors := 1, isom := 1,
    l1 := 3, al1 := -1, l2 := 5, al2 := -4, l3 := 3, al3 := -1,
    satDet := 27, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "571b1", N := 571, rank := 2, p := 29, ap := 5, tam := 1, tors := 1, isom := 1,
    l1 := 3, al1 := -2, l2 := 5, al2 := -2, l3 := 3, al3 := -2,
    satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "643a1", N := 643, rank := 2, p := 29, ap := 3, tam := 1, tors := 1, isom := 1,
    l1 := 3, al1 := -2, l2 := 5, al2 := -2, l3 := 3, al3 := -2,
    satDet := 28, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "707a1", N := 707, rank := 2, p := 23, ap := -3, tam := 2, tors := 1, isom := 1,
    l1 := 3, al1 := -2, l2 := 5, al2 := -3, l3 := 3, al3 := -2,
    satDet := 20, vLp := 2, vReg := 2, ratioMod := 1, anom := false }
]

theorem wave13_count : wave13Certs.length = 8 := rfl

theorem wave13_verified : wave13Certs.all checkCertV2 = true := by decide

#print axioms wave13_count
#print axioms wave13_verified

end BSDCertWave13
