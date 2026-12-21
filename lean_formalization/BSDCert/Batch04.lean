import BSDCert.Core

/-!
# BSD 5-Gate Certificate Batch 04

Rows 52..68 of 308 (17 certificates).
Pure Lean 4.36.0 kernel verification via `by decide` (zero `native_decide`).
-/

namespace BSDCert

/-- Batch 04 certificates (17 records). -/
def batch04Certs : List FiveGateCert := [
  { label := "681c1", N := 681, rank := 2, p := 17, ap := -6, tam := 2, tors := 1, isom := 1, l1 := 13, al1 := -2, l2 := 2, al2 := -2, l3 := 5, al3 := -4, satDet := 16, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "707a1", N := 707, rank := 2, p := 5, ap := -3, tam := 2, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 2, al2 := -2, l3 := 3, al3 := -2, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "707a1", N := 707, rank := 2, p := 11, ap := -4, tam := 2, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 3, al2 := -2, l3 := 13, al3 := -1, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "707a1", N := 707, rank := 2, p := 13, ap := -1, tam := 2, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 2, al2 := -2, l3 := 3, al3 := -2, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "707a1", N := 707, rank := 2, p := 17, ap := -7, tam := 2, tors := 1, isom := 1, l1 := 5, al1 := -3, l2 := 2, al2 := -2, l3 := 3, al3 := -2, satDet := 15, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "707a1", N := 707, rank := 2, p := 19, ap := -7, tam := 2, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 3, al2 := -2, l3 := 3, al3 := -2, satDet := 16, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "709a1", N := 709, rank := 2, p := 5, ap := -3, tam := 1, tors := 1, isom := 1, l1 := 7, al1 := -4, l2 := 2, al2 := -2, l3 := 7, al3 := -4, satDet := 4, vLp := 3, vReg := 3, ratioMod := 1, anom := false },
  { label := "709a1", N := 709, rank := 2, p := 7, ap := -4, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 17, al2 := -4, l3 := 3, al3 := -1, satDet := 6, vLp := 4, vReg := 4, ratioMod := 1, anom := false },
  { label := "709a1", N := 709, rank := 2, p := 11, ap := -1, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 17, al2 := -4, l3 := 7, al3 := -4, satDet := 5, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "709a1", N := 709, rank := 2, p := 13, ap := -4, tam := 1, tors := 1, isom := 1, l1 := 3, al1 := -1, l2 := 2, al2 := -2, l3 := 3, al3 := -1, satDet := 10, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "709a1", N := 709, rank := 2, p := 17, ap := -4, tam := 1, tors := 1, isom := 1, l1 := 3, al1 := -1, l2 := 2, al2 := -2, l3 := 3, al3 := -1, satDet := 15, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "718b1", N := 718, rank := 2, p := 5, ap := -3, tam := 2, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 23, al2 := 4, l3 := 3, al3 := -2, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "718b1", N := 718, rank := 2, p := 7, ap := -5, tam := 2, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 13, al2 := -2, l3 := 3, al3 := -2, satDet := 3, vLp := 3, vReg := 3, ratioMod := 1, anom := false },
  { label := "718b1", N := 718, rank := 2, p := 11, ap := -6, tam := 2, tors := 1, isom := 1, l1 := 7, al1 := -5, l2 := 3, al2 := -2, l3 := 17, al3 := 5, satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "718b1", N := 718, rank := 2, p := 13, ap := -2, tam := 2, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 7, al2 := -5, l3 := 3, al3 := -2, satDet := 5, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "718b1", N := 718, rank := 2, p := 17, ap := 5, tam := 2, tors := 1, isom := 1, l1 := 5, al1 := -3, l2 := 3, al2 := -2, l3 := 3, al3 := -2, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "794a1", N := 794, rank := 2, p := 7, ap := -3, tam := 2, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 19, al2 := -6, l3 := 3, al3 := -2, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false }
]

/-- Exact certificate count for batch 04. -/
theorem batch04_count : batch04Certs.length = 17 := rfl

/-- Kernel-checked verification for all 17 certificates in batch 04. -/
theorem batch04_verified : batch04Certs.all checkCert = true := by decide

end BSDCert
