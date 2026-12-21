import BSDCert.Core

/-!
# BSD 5-Gate Certificate Batch 12

Rows 188..204 of 308 (17 certificates).
Pure Lean 4.36.0 kernel verification via `by decide` (zero `native_decide`).
-/

namespace BSDCert

/-- Batch 12 certificates (17 records). -/
def batch12Certs : List FiveGateCert := [
  { label := "1594a1", N := 1594, rank := 2, p := 11, ap := -4, tam := 10, tors := 1, isom := 1, l1 := 3, al1 := -3, l2 := 13, al2 := -3, l3 := 3, al3 := -3, satDet := 10, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1608a1", N := 1608, rank := 2, p := 7, ap := -4, tam := 8, tors := 1, isom := 1, l1 := 5, al1 := -4, l2 := 17, al2 := -3, l3 := 5, al3 := -4, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1608a1", N := 1608, rank := 2, p := 11, ap := -6, tam := 8, tors := 1, isom := 1, l1 := 5, al1 := -4, l2 := 47, al2 := -13, l3 := 7, al3 := -4, satDet := 10, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1608a1", N := 1608, rank := 2, p := 13, ap := -4, tam := 8, tors := 1, isom := 1, l1 := 11, al1 := -6, l2 := 5, al2 := -4, l3 := 5, al3 := -4, satDet := 12, vLp := 4, vReg := 4, ratioMod := 1, anom := false },
  { label := "1611d1", N := 1611, rank := 2, p := 5, ap := -3, tam := 4, tors := 1, isom := 1, l1 := 7, al1 := -4, l2 := 2, al2 := -2, l3 := 7, al3 := -4, satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1611d1", N := 1611, rank := 2, p := 7, ap := -4, tam := 4, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 41, al2 := -12, l3 := 5, al3 := -3, satDet := 5, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1611d1", N := 1611, rank := 2, p := 11, ap := -4, tam := 4, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 13, al2 := -1, l3 := 7, al3 := -4, satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1611d1", N := 1611, rank := 2, p := 13, ap := -1, tam := 4, tors := 1, isom := 1, l1 := 5, al1 := -3, l2 := 2, al2 := -2, l3 := 5, al3 := -3, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1613a1", N := 1613, rank := 2, p := 7, ap := -4, tam := 1, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 17, al2 := -3, l3 := 3, al3 := -2, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1613a1", N := 1613, rank := 2, p := 13, ap := -6, tam := 1, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 7, al2 := -4, l3 := 3, al3 := -2, satDet := 11, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1621a1", N := 1621, rank := 2, p := 5, ap := -3, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 7, al2 := -2, l3 := 2, al3 := -1, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1621a1", N := 1621, rank := 2, p := 7, ap := -2, tam := 1, tors := 1, isom := 1, l1 := 5, al1 := -3, l2 := 13, al2 := -2, l3 := 5, al3 := -3, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1621a1", N := 1621, rank := 2, p := 11, ap := -4, tam := 1, tors := 1, isom := 1, l1 := 13, al1 := -2, l2 := 2, al2 := -1, l3 := 2, al3 := -1, satDet := 6, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1621a1", N := 1621, rank := 2, p := 13, ap := -2, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 19, al2 := -8, l3 := 2, al3 := -1, satDet := 6, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1627a1", N := 1627, rank := 2, p := 7, ap := -4, tam := 1, tors := 1, isom := 1, l1 := 3, al1 := -1, l2 := 13, al2 := -2, l3 := 3, al3 := -1, satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1627a1", N := 1627, rank := 2, p := 11, ap := -6, tam := 1, tors := 1, isom := 1, l1 := 7, al1 := -4, l2 := 2, al2 := -1, l3 := 2, al3 := -1, satDet := 5, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1627a1", N := 1627, rank := 2, p := 13, ap := -2, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 7, al2 := -4, l3 := 2, al3 := -1, satDet := 7, vLp := 2, vReg := 2, ratioMod := 1, anom := false }
]

/-- Exact certificate count for batch 12. -/
theorem batch12_count : batch12Certs.length = 17 := rfl

/-- Kernel-checked verification for all 17 certificates in batch 12. -/
theorem batch12_verified : batch12Certs.all checkCert = true := by decide

end BSDCert
