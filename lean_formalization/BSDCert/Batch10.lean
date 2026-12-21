import BSDCert.Core

/-!
# BSD 5-Gate Certificate Batch 10

Rows 154..170 of 308 (17 certificates).
Pure Lean 4.36.0 kernel verification via `by decide` (zero `native_decide`).
-/

namespace BSDCert

/-- Batch 10 certificates (17 records). -/
def batch10Certs : List FiveGateCert := [
  { label := "1431a1", N := 1431, rank := 2, p := 11, ap := -3, tam := 3, tors := 1, isom := 1, l1 := 7, al1 := -4, l2 := 2, al2 := -1, l3 := 2, al3 := -1, satDet := 5, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1431a1", N := 1431, rank := 2, p := 13, ap := -6, tam := 3, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 7, al2 := -4, l3 := 2, al3 := -1, satDet := 7, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1436a1", N := 1436, rank := 2, p := 5, ap := -3, tam := 3, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 7, al2 := -3, l3 := 3, al3 := -2, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1436a1", N := 1436, rank := 2, p := 7, ap := -3, tam := 3, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 47, al2 := -6, l3 := 3, al3 := -2, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1436a1", N := 1436, rank := 2, p := 11, ap := -4, tam := 3, tors := 1, isom := 1, l1 := 13, al1 := -4, l2 := 3, al2 := -2, l3 := 7, al3 := -3, satDet := 5, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1436a1", N := 1436, rank := 2, p := 13, ap := -4, tam := 3, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 31, al2 := 7, l3 := 3, al3 := -2, satDet := 5, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1446a1", N := 1446, rank := 2, p := 5, ap := -3, tam := 4, tors := 1, isom := 1, l1 := 11, al1 := -4, l2 := 23, al2 := -9, l3 := 17, al3 := -4, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1446a1", N := 1446, rank := 2, p := 7, ap := -5, tam := 4, tors := 1, isom := 1, l1 := 5, al1 := -3, l2 := 17, al2 := -4, l3 := 5, al3 := -3, satDet := 5, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1446a1", N := 1446, rank := 2, p := 11, ap := -4, tam := 4, tors := 1, isom := 1, l1 := 7, al1 := -5, l2 := 17, al2 := -4, l3 := 17, al3 := -4, satDet := 9, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1466b1", N := 1466, rank := 2, p := 7, ap := -4, tam := 10, tors := 1, isom := 1, l1 := 5, al1 := -4, l2 := 3, al2 := -3, l3 := 3, al3 := -3, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1466b1", N := 1466, rank := 2, p := 11, ap := -6, tam := 10, tors := 1, isom := 1, l1 := 3, al1 := -3, l2 := 17, al2 := -7, l3 := 3, al3 := -3, satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1466b1", N := 1466, rank := 2, p := 13, ap := -4, tam := 10, tors := 1, isom := 1, l1 := 11, al1 := -6, l2 := 3, al2 := -3, l3 := 3, al3 := -3, satDet := 7, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1477a1", N := 1477, rank := 2, p := 5, ap := -1, tam := 2, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 23, al2 := -6, l3 := 2, al3 := -1, satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1477a1", N := 1477, rank := 2, p := 11, ap := -5, tam := 2, tors := 1, isom := 1, l1 := 13, al1 := -5, l2 := 2, al2 := -1, l3 := 2, al3 := -1, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1477a1", N := 1477, rank := 2, p := 13, ap := -5, tam := 2, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 19, al2 := -1, l3 := 2, al3 := -1, satDet := 12, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1480a1", N := 1480, rank := 2, p := 7, ap := -5, tam := 8, tors := 1, isom := 1, l1 := 13, al1 := -4, l2 := 3, al2 := -3, l3 := 3, al3 := -3, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1480a1", N := 1480, rank := 2, p := 11, ap := -3, tam := 8, tors := 1, isom := 1, l1 := 3, al1 := -3, l2 := 17, al2 := -4, l3 := 3, al3 := -3, satDet := 10, vLp := 2, vReg := 2, ratioMod := 1, anom := false }
]

/-- Exact certificate count for batch 10. -/
theorem batch10_count : batch10Certs.length = 17 := rfl

/-- Kernel-checked verification for all 17 certificates in batch 10. -/
theorem batch10_verified : batch10Certs.all checkCert = true := by decide

end BSDCert
