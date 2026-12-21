import BSDCert.Core

/-!
# BSD 5-Gate Certificate Batch 03

Rows 35..51 of 308 (17 certificates).
Pure Lean 4.36.0 kernel verification via `by decide` (zero `native_decide`).
-/

namespace BSDCert

/-- Batch 03 certificates (17 records). -/
def batch03Certs : List FiveGateCert := [
  { label := "643a1", N := 643, rank := 2, p := 11, ap := -6, tam := 1, tors := 1, isom := 1, l1 := 5, al1 := -2, l2 := 2, al2 := -1, l3 := 2, al3 := -1, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "643a1", N := 643, rank := 2, p := 13, ap := -4, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 5, al2 := -2, l3 := 2, al3 := -1, satDet := 9, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "643a1", N := 643, rank := 2, p := 17, ap := -4, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 3, al2 := -2, l3 := 2, al3 := -1, satDet := 16, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "643a1", N := 643, rank := 2, p := 19, ap := -4, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 3, al2 := -2, l3 := 2, al3 := -1, satDet := 16, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "643a1", N := 643, rank := 2, p := 23, ap := -1, tam := 1, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 2, al2 := -1, l3 := 2, al3 := -1, satDet := 18, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "655a1", N := 655, rank := 2, p := 7, ap := -3, tam := 2, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 3, al2 := -3, l3 := 3, al3 := -3, satDet := 6, vLp := 3, vReg := 3, ratioMod := 1, anom := false },
  { label := "655a1", N := 655, rank := 2, p := 11, ap := -4, tam := 2, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 7, al2 := -3, l3 := 3, al3 := -3, satDet := 10, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "655a1", N := 655, rank := 2, p := 13, ap := -5, tam := 2, tors := 1, isom := 1, l1 := 7, al1 := -3, l2 := 2, al2 := -2, l3 := 3, al3 := -3, satDet := 7, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "655a1", N := 655, rank := 2, p := 17, ap := -2, tam := 2, tors := 1, isom := 1, l1 := 3, al1 := -3, l2 := 2, al2 := -2, l3 := 3, al3 := -3, satDet := 5, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "655a1", N := 655, rank := 2, p := 19, ap := -6, tam := 2, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 3, al2 := -3, l3 := 3, al3 := -3, satDet := 13, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "664a1", N := 664, rank := 2, p := 7, ap := -5, tam := 4, tors := 1, isom := 1, l1 := 5, al1 := -4, l2 := 3, al2 := -3, l3 := 3, al3 := -3, satDet := 6, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "664a1", N := 664, rank := 2, p := 11, ap := -3, tam := 4, tors := 1, isom := 1, l1 := 3, al1 := -3, l2 := 37, al2 := -3, l3 := 3, al3 := -3, satDet := 8, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "664a1", N := 664, rank := 2, p := 13, ap := -4, tam := 4, tors := 1, isom := 1, l1 := 17, al1 := -3, l2 := 3, al2 := -3, l3 := 3, al3 := -3, satDet := 8, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "664a1", N := 664, rank := 2, p := 17, ap := -3, tam := 4, tors := 1, isom := 1, l1 := 3, al1 := -3, l2 := 5, al2 := -4, l3 := 3, al3 := -3, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "681c1", N := 681, rank := 2, p := 7, ap := -3, tam := 2, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 11, al2 := -5, l3 := 5, al3 := -4, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "681c1", N := 681, rank := 2, p := 11, ap := -5, tam := 2, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 7, al2 := -3, l3 := 7, al3 := -3, satDet := 9, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "681c1", N := 681, rank := 2, p := 13, ap := -2, tam := 2, tors := 1, isom := 1, l1 := 7, al1 := -3, l2 := 2, al2 := -2, l3 := 5, al3 := -4, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false }
]

/-- Exact certificate count for batch 03. -/
theorem batch03_count : batch03Certs.length = 17 := rfl

/-- Kernel-checked verification for all 17 certificates in batch 03. -/
theorem batch03_verified : batch03Certs.all checkCert = true := by decide

end BSDCert
