import BSDCert.Core

/-!
# BSD 5-Gate Certificate Batch 05

Rows 69..85 of 308 (17 certificates).
Pure Lean 4.36.0 kernel verification via `by decide` (zero `native_decide`).
-/

namespace BSDCert

/-- Batch 05 certificates (17 records). -/
def batch05Certs : List FiveGateCert := [
  { label := "794a1", N := 794, rank := 2, p := 13, ap := -4, tam := 2, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 5, al2 := -4, l3 := 3, al3 := -2, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "794a1", N := 794, rank := 2, p := 17, ap := -8, tam := 2, tors := 1, isom := 1, l1 := 19, al1 := -6, l2 := 3, al2 := -2, l3 := 3, al3 := -2, satDet := 16, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "817a1", N := 817, rank := 2, p := 5, ap := -2, tam := 2, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 17, al2 := -3, l3 := 3, al3 := -2, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "817a1", N := 817, rank := 2, p := 7, ap := -4, tam := 2, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 11, al2 := -5, l3 := 3, al3 := -2, satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "817a1", N := 817, rank := 2, p := 11, ap := -5, tam := 2, tors := 1, isom := 1, l1 := 5, al1 := -2, l2 := 3, al2 := -2, l3 := 5, al3 := -2, satDet := 10, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "817a1", N := 817, rank := 2, p := 13, ap := -3, tam := 2, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 5, al2 := -2, l3 := 3, al3 := -2, satDet := 6, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "817a1", N := 817, rank := 2, p := 17, ap := -3, tam := 2, tors := 1, isom := 1, l1 := 7, al1 := -4, l2 := 3, al2 := -2, l3 := 3, al3 := -2, satDet := 10, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "916c1", N := 916, rank := 2, p := 5, ap := -3, tam := 3, tors := 1, isom := 1, l1 := 3, al1 := -3, l2 := 13, al2 := -4, l3 := 3, al3 := -3, satDet := 1, vLp := 3, vReg := 3, ratioMod := 1, anom := false },
  { label := "916c1", N := 916, rank := 2, p := 7, ap := -4, tam := 3, tors := 1, isom := 1, l1 := 5, al1 := -3, l2 := 3, al2 := -3, l3 := 3, al3 := -3, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "916c1", N := 916, rank := 2, p := 11, ap := -3, tam := 3, tors := 1, isom := 1, l1 := 3, al1 := -3, l2 := 17, al2 := -7, l3 := 3, al3 := -3, satDet := 5, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "916c1", N := 916, rank := 2, p := 13, ap := -4, tam := 3, tors := 1, isom := 1, l1 := 5, al1 := -3, l2 := 3, al2 := -3, l3 := 3, al3 := -3, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "944e1", N := 944, rank := 2, p := 5, ap := -3, tam := 4, tors := 1, isom := 1, l1 := 3, al1 := -3, l2 := 7, al2 := -3, l3 := 3, al3 := -3, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "944e1", N := 944, rank := 2, p := 7, ap := -3, tam := 4, tors := 1, isom := 1, l1 := 5, al1 := -3, l2 := 3, al2 := -3, l3 := 3, al3 := -3, satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "944e1", N := 944, rank := 2, p := 11, ap := -6, tam := 4, tors := 1, isom := 1, l1 := 3, al1 := -3, l2 := 7, al2 := -3, l3 := 3, al3 := -3, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "944e1", N := 944, rank := 2, p := 13, ap := -6, tam := 4, tors := 1, isom := 1, l1 := 5, al1 := -3, l2 := 3, al2 := -3, l3 := 3, al3 := -3, satDet := 11, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "997b1", N := 997, rank := 2, p := 7, ap := -2, tam := 1, tors := 1, isom := 1, l1 := 3, al1 := -1, l2 := 11, al2 := -2, l3 := 3, al3 := -1, satDet := 6, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "997b1", N := 997, rank := 2, p := 11, ap := -2, tam := 1, tors := 1, isom := 1, l1 := 5, al1 := -4, l2 := 7, al2 := -2, l3 := 7, al3 := -2, satDet := 9, vLp := 2, vReg := 2, ratioMod := 1, anom := false }
]

/-- Exact certificate count for batch 05. -/
theorem batch05_count : batch05Certs.length = 17 := rfl

/-- Kernel-checked verification for all 17 certificates in batch 05. -/
theorem batch05_verified : batch05Certs.all checkCert = true := by decide

end BSDCert
