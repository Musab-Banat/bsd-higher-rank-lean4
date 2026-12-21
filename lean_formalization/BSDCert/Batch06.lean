import BSDCert.Core

/-!
# BSD 5-Gate Certificate Batch 06

Rows 86..102 of 266 (17 certificates).
Pure Lean 4.36.0 kernel verification via `by decide` (zero `native_decide`).
-/

namespace BSDCert

/-- Batch 06 certificates (17 records). -/
def batch06Certs : List FiveGateCert := [
  { label := "997b1", N := 997, rank := 2, p := 13, ap := -5, tam := 1, tors := 1, isom := 1, l1 := 3, al1 := -1, l2 := 5, al2 := -4, l3 := 3, al3 := -1, satDet := 6, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "997c1", N := 997, rank := 2, p := 5, ap := -2, tam := 1, tors := 1, isom := 1, l1 := 7, al1 := -4, l2 := 2, al2 := -2, l3 := 7, al3 := -4, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "997c1", N := 997, rank := 2, p := 7, ap := -4, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 11, al2 := -2, l3 := 3, al3 := -1, satDet := 6, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "997c1", N := 997, rank := 2, p := 11, ap := -2, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 13, al2 := -1, l3 := 5, al3 := -2, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "997c1", N := 997, rank := 2, p := 13, ap := -1, tam := 1, tors := 1, isom := 1, l1 := 3, al1 := -1, l2 := 2, al2 := -2, l3 := 3, al3 := -1, satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1001c1", N := 1001, rank := 2, p := 5, ap := -3, tam := 12, tors := 1, isom := 1, l1 := 3, al1 := -3, l2 := 2, al2 := -2, l3 := 3, al3 := -3, satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1001c1", N := 1001, rank := 2, p := 17, ap := -8, tam := 12, tors := 1, isom := 1, l1 := 3, al1 := -3, l2 := 2, al2 := -2, l3 := 3, al3 := -3, satDet := 13, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1028a1", N := 1028, rank := 2, p := 7, ap := -4, tam := 3, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 11, al2 := -5, l3 := 3, al3 := -2, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1028a1", N := 1028, rank := 2, p := 11, ap := -5, tam := 3, tors := 1, isom := 1, l1 := 5, al1 := -4, l2 := 3, al2 := -2, l3 := 7, al3 := -4, satDet := 5, vLp := 3, vReg := 3, ratioMod := 1, anom := false },
  { label := "1028a1", N := 1028, rank := 2, p := 17, ap := -7, tam := 3, tors := 1, isom := 1, l1 := 7, al1 := -4, l2 := 3, al2 := -2, l3 := 3, al3 := -2, satDet := 15, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1034a1", N := 1034, rank := 2, p := 5, ap := -2, tam := 2, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 17, al2 := -8, l3 := 3, al3 := -2, satDet := 2, vLp := 3, vReg := 3, ratioMod := 1, anom := false },
  { label := "1034a1", N := 1034, rank := 2, p := 7, ap := -5, tam := 2, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 23, al2 := 3, l3 := 3, al3 := -2, satDet := 6, vLp := 3, vReg := 3, ratioMod := 1, anom := false },
  { label := "1034a1", N := 1034, rank := 2, p := 13, ap := -3, tam := 2, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 5, al2 := -2, l3 := 3, al3 := -2, satDet := 11, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1070a1", N := 1070, rank := 2, p := 7, ap := -4, tam := 4, tors := 1, isom := 1, l1 := 13, al1 := -3, l2 := 3, al2 := -3, l3 := 3, al3 := -3, satDet := 5, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1070a1", N := 1070, rank := 2, p := 11, ap := -5, tam := 4, tors := 1, isom := 1, l1 := 3, al1 := -3, l2 := 13, al2 := -3, l3 := 3, al3 := -3, satDet := 5, vLp := 3, vReg := 3, ratioMod := 1, anom := false },
  { label := "1070a1", N := 1070, rank := 2, p := 13, ap := -3, tam := 4, tors := 1, isom := 1, l1 := 11, al1 := -5, l2 := 3, al2 := -3, l3 := 3, al3 := -3, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1073a1", N := 1073, rank := 2, p := 7, ap := -1, tam := 2, tors := 1, isom := 1, l1 := 3, al1 := -1, l2 := 71, al2 := -15, l3 := 3, al3 := -1, satDet := 5, vLp := 2, vReg := 2, ratioMod := 1, anom := false }
]

/-- Exact certificate count for batch 06. -/
theorem batch06_count : batch06Certs.length = 17 := rfl

/-- Kernel-checked verification for all 17 certificates in batch 06. -/
theorem batch06_verified : batch06Certs.all checkCert = true := by decide

end BSDCert
