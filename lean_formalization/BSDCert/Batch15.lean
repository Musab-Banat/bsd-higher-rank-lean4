import BSDCert.Core

/-!
# BSD 5-Gate Certificate Batch 15

Rows 239..255 of 266 (17 certificates).
Pure Lean 4.36.0 kernel verification via `by decide` (zero `native_decide`).
-/

namespace BSDCert

/-- Batch 15 certificates (17 records). -/
def batch15Certs : List FiveGateCert := [
  { label := "1717b1", N := 1717, rank := 2, p := 5, ap := -2, tam := 1, tors := 1, isom := 1, l1 := 7, al1 := -1, l2 := 2, al2 := -2, l3 := 7, al3 := -1, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1717b1", N := 1717, rank := 2, p := 7, ap := -1, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 13, al2 := -5, l3 := 3, al3 := -1, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1717b1", N := 1717, rank := 2, p := 11, ap := -3, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 29, al2 := -2, l3 := 5, al3 := -2, satDet := 6, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1717b1", N := 1717, rank := 2, p := 13, ap := -5, tam := 1, tors := 1, isom := 1, l1 := 3, al1 := -1, l2 := 2, al2 := -2, l3 := 3, al3 := -1, satDet := 9, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1732a1", N := 1732, rank := 2, p := 5, ap := -2, tam := 3, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 13, al2 := -1, l3 := 3, al3 := -2, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1732a1", N := 1732, rank := 2, p := 7, ap := -5, tam := 3, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 11, al2 := -2, l3 := 3, al3 := -2, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1732a1", N := 1732, rank := 2, p := 11, ap := -2, tam := 3, tors := 1, isom := 1, l1 := 5, al1 := -2, l2 := 3, al2 := -2, l3 := 5, al3 := -2, satDet := 7, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1732a1", N := 1732, rank := 2, p := 13, ap := -1, tam := 3, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 5, al2 := -2, l3 := 3, al3 := -2, satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1738a1", N := 1738, rank := 2, p := 5, ap := -3, tam := 4, tors := 1, isom := 1, l1 := 13, al1 := -3, l2 := 3, al2 := -1, l3 := 13, al3 := -3, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1738a1", N := 1738, rank := 2, p := 7, ap := -3, tam := 4, tors := 1, isom := 1, l1 := 3, al1 := -1, l2 := 29, al2 := -6, l3 := 3, al3 := -1, satDet := 4, vLp := 3, vReg := 3, ratioMod := 1, anom := false },
  { label := "1745d1", N := 1745, rank := 2, p := 7, ap := -4, tam := 2, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 13, al2 := -2, l3 := 3, al3 := -1, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1748a1", N := 1748, rank := 2, p := 7, ap := -2, tam := 6, tors := 1, isom := 1, l1 := 3, al1 := -1, l2 := 17, al2 := -4, l3 := 3, al3 := -1, satDet := 5, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1793b1", N := 1793, rank := 2, p := 5, ap := -2, tam := 2, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 2, al2 := -2, l3 := 3, al3 := -2, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1793b1", N := 1793, rank := 2, p := 7, ap := -2, tam := 2, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 13, al2 := -2, l3 := 3, al3 := -2, satDet := 6, vLp := 3, vReg := 3, ratioMod := 1, anom := false },
  { label := "1832b1", N := 1832, rank := 2, p := 5, ap := -3, tam := 2, tors := 1, isom := 1, l1 := 7, al1 := -4, l2 := 3, al2 := -1, l3 := 7, al3 := -4, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1832b1", N := 1832, rank := 2, p := 7, ap := -4, tam := 2, tors := 1, isom := 1, l1 := 3, al1 := -1, l2 := 11, al2 := -5, l3 := 3, al3 := -1, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1873a1", N := 1873, rank := 2, p := 5, ap := -2, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 37, al2 := -2, l3 := 2, al3 := -1, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false }
]

/-- Exact certificate count for batch 15. -/
theorem batch15_count : batch15Certs.length = 17 := rfl

/-- Kernel-checked verification for all 17 certificates in batch 15. -/
theorem batch15_verified : batch15Certs.all checkCert = true := by decide

end BSDCert
