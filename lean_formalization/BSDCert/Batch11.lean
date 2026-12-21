import BSDCert.Core

/-!
# BSD 5-Gate Certificate Batch 11

Rows 171..187 of 308 (17 certificates).
Pure Lean 4.36.0 kernel verification via `by decide` (zero `native_decide`).
-/

namespace BSDCert

/-- Batch 11 certificates (17 records). -/
def batch11Certs : List FiveGateCert := [
  { label := "1480a1", N := 1480, rank := 2, p := 13, ap := -4, tam := 8, tors := 1, isom := 1, l1 := 19, al1 := -4, l2 := 3, al2 := -3, l3 := 3, al3 := -3, satDet := 10, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1483a1", N := 1483, rank := 2, p := 7, ap := -3, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 17, al2 := 3, l3 := 3, al3 := -2, satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1483a1", N := 1483, rank := 2, p := 11, ap := -6, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 3, al2 := -2, l3 := 7, al3 := -3, satDet := 6, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1483a1", N := 1483, rank := 2, p := 13, ap := -3, tam := 1, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 2, al2 := -2, l3 := 3, al3 := -2, satDet := 5, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1531a1", N := 1531, rank := 2, p := 5, ap := -3, tam := 1, tors := 1, isom := 1, l1 := 7, al1 := -4, l2 := 13, al2 := -1, l3 := 7, al3 := -4, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1531a1", N := 1531, rank := 2, p := 7, ap := -4, tam := 1, tors := 1, isom := 1, l1 := 5, al1 := -3, l2 := 11, al2 := -5, l3 := 5, al3 := -3, satDet := 6, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1531a1", N := 1531, rank := 2, p := 11, ap := -5, tam := 1, tors := 1, isom := 1, l1 := 7, al1 := -4, l2 := 13, al2 := -1, l3 := 7, al3 := -4, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1531a1", N := 1531, rank := 2, p := 13, ap := -1, tam := 1, tors := 1, isom := 1, l1 := 5, al1 := -3, l2 := 7, al2 := -4, l3 := 5, al3 := -3, satDet := 10, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1534b1", N := 1534, rank := 2, p := 5, ap := -1, tam := 4, tors := 1, isom := 1, l1 := 3, al1 := -3, l2 := 23, al2 := -6, l3 := 3, al3 := -3, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1534b1", N := 1534, rank := 2, p := 7, ap := -5, tam := 4, tors := 1, isom := 1, l1 := 17, al1 := -6, l2 := 3, al2 := -3, l3 := 3, al3 := -3, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1570b1", N := 1570, rank := 2, p := 7, ap := -3, tam := 4, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 17, al2 := -3, l3 := 3, al3 := -2, satDet := 6, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1576a1", N := 1576, rank := 2, p := 5, ap := -2, tam := 4, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 13, al2 := -4, l3 := 3, al3 := -2, satDet := 3, vLp := 3, vReg := 3, ratioMod := 1, anom := false },
  { label := "1576a1", N := 1576, rank := 2, p := 7, ap := -5, tam := 4, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 11, al2 := -2, l3 := 3, al3 := -2, satDet := 5, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1591a1", N := 1591, rank := 2, p := 5, ap := -2, tam := 6, tors := 1, isom := 1, l1 := 7, al1 := -4, l2 := 2, al2 := -2, l3 := 7, al3 := -4, satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1591a1", N := 1591, rank := 2, p := 7, ap := -4, tam := 6, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 11, al2 := -5, l3 := 5, al3 := -2, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1591a1", N := 1591, rank := 2, p := 11, ap := -5, tam := 6, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 13, al2 := 1, l3 := 5, al3 := -2, satDet := 5, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1594a1", N := 1594, rank := 2, p := 7, ap := -4, tam := 10, tors := 1, isom := 1, l1 := 5, al1 := -4, l2 := 3, al2 := -3, l3 := 3, al3 := -3, satDet := 6, vLp := 2, vReg := 2, ratioMod := 1, anom := false }
]

/-- Exact certificate count for batch 11. -/
theorem batch11_count : batch11Certs.length = 17 := rfl

/-- Kernel-checked verification for all 17 certificates in batch 11. -/
theorem batch11_verified : batch11Certs.all checkCert = true := by decide

end BSDCert
