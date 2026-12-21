import BSDCert.Core

/-!
# BSD 5-Gate Certificate Batch 14

Rows 222..238 of 308 (17 certificates).
Pure Lean 4.36.0 kernel verification via `by decide` (zero `native_decide`).
-/

namespace BSDCert

/-- Batch 14 certificates (17 records). -/
def batch14Certs : List FiveGateCert := [
  { label := "1674d1", N := 1674, rank := 2, p := 7, ap := -5, tam := 6, tors := 1, isom := 1, l1 := 5, al1 := -4, l2 := 17, al2 := -3, l3 := 5, al3 := -4, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1674d1", N := 1674, rank := 2, p := 11, ap := -3, tam := 6, tors := 1, isom := 1, l1 := 5, al1 := -4, l2 := 23, al2 := -7, l3 := 13, al3 := -4, satDet := 6, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1688a1", N := 1688, rank := 2, p := 5, ap := -3, tam := 4, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 7, al2 := -2, l3 := 3, al3 := -2, satDet := 1, vLp := 3, vReg := 3, ratioMod := 1, anom := false },
  { label := "1688a1", N := 1688, rank := 2, p := 7, ap := -2, tam := 4, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 11, al2 := -5, l3 := 3, al3 := -2, satDet := 1, vLp := 3, vReg := 3, ratioMod := 1, anom := false },
  { label := "1688a1", N := 1688, rank := 2, p := 11, ap := -5, tam := 4, tors := 1, isom := 1, l1 := 17, al1 := -2, l2 := 3, al2 := -2, l3 := 7, al3 := -2, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1688a1", N := 1688, rank := 2, p := 13, ap := -3, tam := 4, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 17, al2 := -2, l3 := 3, al3 := -2, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1696d1", N := 1696, rank := 2, p := 5, ap := -2, tam := 4, tors := 1, isom := 1, l1 := 3, al1 := -3, l2 := 7, al2 := -2, l3 := 3, al3 := -3, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1696d1", N := 1696, rank := 2, p := 7, ap := -2, tam := 4, tors := 1, isom := 1, l1 := 5, al1 := -2, l2 := 3, al2 := -3, l3 := 3, al3 := -3, satDet := 3, vLp := 3, vReg := 3, ratioMod := 1, anom := false },
  { label := "1696d1", N := 1696, rank := 2, p := 11, ap := -6, tam := 4, tors := 1, isom := 1, l1 := 3, al1 := -3, l2 := 7, al2 := -2, l3 := 3, al3 := -3, satDet := 9, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1696d1", N := 1696, rank := 2, p := 13, ap := -3, tam := 4, tors := 1, isom := 1, l1 := 7, al1 := -2, l2 := 3, al2 := -3, l3 := 3, al3 := -3, satDet := 6, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1696e1", N := 1696, rank := 2, p := 7, ap := -4, tam := 4, tors := 1, isom := 1, l1 := 3, al1 := -1, l2 := 17, al2 := -3, l3 := 3, al3 := -1, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1696e1", N := 1696, rank := 2, p := 13, ap := -3, tam := 4, tors := 1, isom := 1, l1 := 3, al1 := -1, l2 := 5, al2 := -4, l3 := 3, al3 := -1, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1701j1", N := 1701, rank := 2, p := 11, ap := -4, tam := 6, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 17, al2 := -6, l3 := 13, al3 := -5, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1701j1", N := 1701, rank := 2, p := 13, ap := -5, tam := 6, tors := 1, isom := 1, l1 := 11, al1 := -4, l2 := 2, al2 := -2, l3 := 5, al3 := -4, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1712d1", N := 1712, rank := 2, p := 7, ap := -2, tam := 4, tors := 1, isom := 1, l1 := 3, al1 := -1, l2 := 11, al2 := -5, l3 := 3, al3 := -1, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1712d1", N := 1712, rank := 2, p := 11, ap := -5, tam := 4, tors := 1, isom := 1, l1 := 5, al1 := -4, l2 := 7, al2 := -2, l3 := 7, al3 := -2, satDet := 6, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1712d1", N := 1712, rank := 2, p := 13, ap := -5, tam := 4, tors := 1, isom := 1, l1 := 3, al1 := -1, l2 := 5, al2 := -4, l3 := 3, al3 := -1, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false }
]

/-- Exact certificate count for batch 14. -/
theorem batch14_count : batch14Certs.length = 17 := rfl

/-- Kernel-checked verification for all 17 certificates in batch 14. -/
theorem batch14_verified : batch14Certs.all checkCert = true := by decide

end BSDCert
