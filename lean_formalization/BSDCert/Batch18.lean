import BSDCert.Core

/-!
# BSD 5-Gate Certificate Batch 18

Rows 290..306 of 308 (17 certificates).
Pure Lean 4.36.0 kernel verification via `by decide` (zero `native_decide`).
-/

namespace BSDCert

/-- Batch 18 certificates (17 records). -/
def batch18Certs : List FiveGateCert := [
  { label := "2015c1", N := 2015, rank := 2, p := 7, ap := -4, tam := 6, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 3, al2 := -3, l3 := 3, al3 := -3, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2021a1", N := 2021, rank := 2, p := 7, ap := -4, tam := 2, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 17, al2 := -3, l3 := 17, al3 := -3, satDet := 6, vLp := 3, vReg := 3, ratioMod := 1, anom := false },
  { label := "2021a1", N := 2021, rank := 2, p := 11, ap := -3, tam := 2, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 23, al2 := -3, l3 := 7, al3 := -4, satDet := 6, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2021a1", N := 2021, rank := 2, p := 13, ap := -7, tam := 2, tors := 1, isom := 1, l1 := 17, al1 := -3, l2 := 2, al2 := -2, l3 := 7, al3 := -4, satDet := 11, vLp := 3, vReg := 3, ratioMod := 1, anom := false },
  { label := "2027a1", N := 2027, rank := 2, p := 7, ap := -2, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 23, al2 := -4, l3 := 3, al3 := -1, satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2027a1", N := 2027, rank := 2, p := 11, ap := -4, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 7, al2 := -2, l3 := 7, al3 := -2, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2031c1", N := 2031, rank := 2, p := 7, ap := -4, tam := 8, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 11, al2 := -2, l3 := 5, al3 := -4, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2032a1", N := 2032, rank := 2, p := 5, ap := -1, tam := 4, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 23, al2 := -1, l3 := 3, al3 := -2, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2032a1", N := 2032, rank := 2, p := 7, ap := -5, tam := 4, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 5, al2 := -1, l3 := 3, al3 := -2, satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2038a1", N := 2038, rank := 2, p := 7, ap := -4, tam := 9, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 13, al2 := -5, l3 := 3, al3 := -2, satDet := 4, vLp := 4, vReg := 4, ratioMod := 1, anom := false },
  { label := "2038a1", N := 2038, rank := 2, p := 11, ap := -6, tam := 9, tors := 1, isom := 1, l1 := 5, al1 := -4, l2 := 3, al2 := -2, l3 := 7, al3 := -4, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2045c1", N := 2045, rank := 2, p := 7, ap := -4, tam := 3, tors := 1, isom := 1, l1 := 3, al1 := -1, l2 := 23, al2 := 3, l3 := 3, al3 := -1, satDet := 5, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2045c1", N := 2045, rank := 2, p := 11, ap := -4, tam := 3, tors := 1, isom := 1, l1 := 7, al1 := -4, l2 := 2, al2 := -1, l3 := 2, al3 := -1, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2045c1", N := 2045, rank := 2, p := 13, ap := -7, tam := 3, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 7, al2 := -4, l3 := 2, al3 := -1, satDet := 6, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2051a1", N := 2051, rank := 2, p := 5, ap := -3, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 13, al2 := -1, l3 := 2, al3 := -1, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2051a1", N := 2051, rank := 2, p := 11, ap := 2, tam := 1, tors := 1, isom := 1, l1 := 3, al1 := -3, l2 := 2, al2 := -1, l3 := 2, al3 := -1, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2051a1", N := 2051, rank := 2, p := 13, ap := -1, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 3, al2 := -3, l3 := 2, al3 := -1, satDet := 7, vLp := 2, vReg := 2, ratioMod := 1, anom := false }
]

/-- Exact certificate count for batch 18. -/
theorem batch18_count : batch18Certs.length = 17 := rfl

/-- Kernel-checked verification for all 17 certificates in batch 18. -/
theorem batch18_verified : batch18Certs.all checkCert = true := by decide

end BSDCert
