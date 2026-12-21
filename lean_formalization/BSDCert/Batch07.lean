import BSDCert.Core

/-!
# BSD 5-Gate Certificate Batch 07

Rows 103..119 of 266 (17 certificates).
Pure Lean 4.36.0 kernel verification via `by decide` (zero `native_decide`).
-/

namespace BSDCert

/-- Batch 07 certificates (17 records). -/
def batch07Certs : List FiveGateCert := [
  { label := "1073a1", N := 1073, rank := 2, p := 11, ap := -3, tam := 2, tors := 1, isom := 1, l1 := 5, al1 := -4, l2 := 23, al2 := -8, l3 := 7, al3 := -1, satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1073a1", N := 1073, rank := 2, p := 13, ap := -6, tam := 2, tors := 1, isom := 1, l1 := 3, al1 := -1, l2 := 5, al2 := -4, l3 := 3, al3 := -1, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1077a1", N := 1077, rank := 2, p := 5, ap := -3, tam := 2, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 7, al2 := -3, l3 := 2, al3 := -1, satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1077a1", N := 1077, rank := 2, p := 7, ap := -3, tam := 2, tors := 1, isom := 1, l1 := 5, al1 := -3, l2 := 11, al2 := -2, l3 := 5, al3 := -3, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1077a1", N := 1077, rank := 2, p := 11, ap := -2, tam := 2, tors := 1, isom := 1, l1 := 13, al1 := -4, l2 := 2, al2 := -1, l3 := 2, al3 := -1, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1077a1", N := 1077, rank := 2, p := 13, ap := -4, tam := 2, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 11, al2 := -2, l3 := 2, al3 := -1, satDet := 12, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1094a1", N := 1094, rank := 2, p := 5, ap := -2, tam := 2, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 23, al2 := -4, l3 := 3, al3 := -2, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1094a1", N := 1094, rank := 2, p := 7, ap := -4, tam := 2, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 13, al2 := -5, l3 := 3, al3 := -2, satDet := 5, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1094a1", N := 1094, rank := 2, p := 11, ap := -3, tam := 2, tors := 1, isom := 1, l1 := 5, al1 := -2, l2 := 3, al2 := -2, l3 := 5, al3 := -2, satDet := 5, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1094a1", N := 1094, rank := 2, p := 13, ap := -5, tam := 2, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 5, al2 := -2, l3 := 3, al3 := -2, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1102a1", N := 1102, rank := 2, p := 5, ap := -3, tam := 4, tors := 1, isom := 1, l1 := 7, al1 := -4, l2 := 3, al2 := -1, l3 := 7, al3 := -4, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1102a1", N := 1102, rank := 2, p := 7, ap := -4, tam := 4, tors := 1, isom := 1, l1 := 3, al1 := -1, l2 := 11, al2 := -5, l3 := 3, al3 := -1, satDet := 5, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1102a1", N := 1102, rank := 2, p := 11, ap := -5, tam := 4, tors := 1, isom := 1, l1 := 7, al1 := -4, l2 := 23, al2 := 4, l3 := 7, al3 := -4, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1102a1", N := 1102, rank := 2, p := 13, ap := -7, tam := 4, tors := 1, isom := 1, l1 := 3, al1 := -1, l2 := 7, al2 := -4, l3 := 3, al3 := -1, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1126a1", N := 1126, rank := 2, p := 5, ap := -2, tam := 2, tors := 1, isom := 1, l1 := 3, al1 := -3, l2 := 7, al2 := -3, l3 := 3, al3 := -3, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1126a1", N := 1126, rank := 2, p := 7, ap := -3, tam := 2, tors := 1, isom := 1, l1 := 5, al1 := -2, l2 := 3, al2 := -3, l3 := 3, al3 := -3, satDet := 5, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1126a1", N := 1126, rank := 2, p := 13, ap := -6, tam := 2, tors := 1, isom := 1, l1 := 7, al1 := -3, l2 := 3, al2 := -3, l3 := 3, al3 := -3, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false }
]

/-- Exact certificate count for batch 07. -/
theorem batch07_count : batch07Certs.length = 17 := rfl

/-- Kernel-checked verification for all 17 certificates in batch 07. -/
theorem batch07_verified : batch07Certs.all checkCert = true := by decide

end BSDCert
