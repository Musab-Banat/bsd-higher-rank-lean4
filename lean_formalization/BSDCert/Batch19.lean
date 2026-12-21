import BSDCert.Core

/-!
# BSD 5-Gate Certificate Batch 19

Rows 307..308 of 308 (2 certificates).
Pure Lean 4.36.0 kernel verification via `by decide` (zero `native_decide`).
-/

namespace BSDCert

/-- Batch 19 certificates (2 records). -/
def batch19Certs : List FiveGateCert := [
  { label := "2056b1", N := 2056, rank := 2, p := 5, ap := -2, tam := 2, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 17, al2 := -3, l3 := 3, al3 := -2, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2056b1", N := 2056, rank := 2, p := 7, ap := -4, tam := 2, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 17, al2 := -3, l3 := 3, al3 := -2, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false }
]

/-- Exact certificate count for batch 19. -/
theorem batch19_count : batch19Certs.length = 2 := rfl

/-- Kernel-checked verification for all 2 certificates in batch 19. -/
theorem batch19_verified : batch19Certs.all checkCert = true := by decide

end BSDCert
