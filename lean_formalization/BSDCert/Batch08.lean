import BSDCert.Core

/-!
# BSD 5-Gate Certificate Batch 08

Rows 120..136 of 266 (17 certificates).
Pure Lean 4.36.0 kernel verification via `by decide` (zero `native_decide`).
-/

namespace BSDCert

/-- Batch 08 certificates (17 records). -/
def batch08Certs : List FiveGateCert := [
  { label := "1132a1", N := 1132, rank := 2, p := 7, ap := -3, tam := 3, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 13, al2 := -5, l3 := 3, al3 := -2, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1132a1", N := 1132, rank := 2, p := 11, ap := -3, tam := 3, tors := 1, isom := 1, l1 := 5, al1 := -4, l2 := 3, al2 := -2, l3 := 7, al3 := -3, satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1132a1", N := 1132, rank := 2, p := 13, ap := -5, tam := 3, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 5, al2 := -4, l3 := 3, al3 := -2, satDet := 5, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1137a1", N := 1137, rank := 2, p := 5, ap := -3, tam := 2, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 7, al2 := -2, l3 := 2, al3 := -1, satDet := 1, vLp := 3, vReg := 3, ratioMod := 1, anom := false },
  { label := "1137a1", N := 1137, rank := 2, p := 7, ap := -2, tam := 2, tors := 1, isom := 1, l1 := 5, al1 := -3, l2 := 23, al2 := -3, l3 := 5, al3 := -3, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1137a1", N := 1137, rank := 2, p := 11, ap := -4, tam := 2, tors := 1, isom := 1, l1 := 13, al1 := -6, l2 := 2, al2 := -1, l3 := 2, al3 := -1, satDet := 6, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1137a1", N := 1137, rank := 2, p := 13, ap := -6, tam := 2, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 17, al2 := -2, l3 := 2, al3 := -1, satDet := 12, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1141a1", N := 1141, rank := 2, p := 5, ap := -3, tam := 5, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 13, al2 := -6, l3 := 2, al3 := -1, satDet := 3, vLp := 5, vReg := 4, ratioMod := 1, anom := false },
  { label := "1141a1", N := 1141, rank := 2, p := 11, ap := -1, tam := 5, tors := 1, isom := 1, l1 := 13, al1 := -6, l2 := 2, al2 := -1, l3 := 2, al3 := -1, satDet := 7, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1141a1", N := 1141, rank := 2, p := 13, ap := -6, tam := 5, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 11, al2 := -1, l3 := 2, al3 := -1, satDet := 7, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1143c1", N := 1143, rank := 2, p := 5, ap := -3, tam := 4, tors := 1, isom := 1, l1 := 7, al1 := -4, l2 := 17, al2 := 2, l3 := 7, al3 := -4, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1143c1", N := 1143, rank := 2, p := 7, ap := -4, tam := 4, tors := 1, isom := 1, l1 := 5, al1 := -3, l2 := 37, al2 := -3, l3 := 5, al3 := -3, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1143c1", N := 1143, rank := 2, p := 11, ap := -6, tam := 4, tors := 1, isom := 1, l1 := 7, al1 := -4, l2 := 29, al2 := -9, l3 := 7, al3 := -4, satDet := 10, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1143c1", N := 1143, rank := 2, p := 13, ap := -7, tam := 4, tors := 1, isom := 1, l1 := 5, al1 := -3, l2 := 7, al2 := -4, l3 := 5, al3 := -3, satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1147a1", N := 1147, rank := 2, p := 5, ap := -2, tam := 2, tors := 1, isom := 1, l1 := 13, al1 := -2, l2 := 43, al2 := 6, l3 := 13, al3 := -2, satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1147a1", N := 1147, rank := 2, p := 7, ap := -5, tam := 2, tors := 1, isom := 1, l1 := 5, al1 := -2, l2 := 13, al2 := -2, l3 := 5, al3 := -2, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1147a1", N := 1147, rank := 2, p := 11, ap := -3, tam := 2, tors := 1, isom := 1, l1 := 5, al1 := -2, l2 := 19, al2 := -6, l3 := 5, al3 := -2, satDet := 8, vLp := 2, vReg := 2, ratioMod := 1, anom := false }
]

/-- Exact certificate count for batch 08. -/
theorem batch08_count : batch08Certs.length = 17 := rfl

/-- Kernel-checked verification for all 17 certificates in batch 08. -/
theorem batch08_verified : batch08Certs.all checkCert = true := by decide

end BSDCert
