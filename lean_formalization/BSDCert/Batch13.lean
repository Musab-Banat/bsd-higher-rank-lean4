import BSDCert.Core

/-!
# BSD 5-Gate Certificate Batch 13

Rows 205..221 of 266 (17 certificates).
Pure Lean 4.36.0 kernel verification via `by decide` (zero `native_decide`).
-/

namespace BSDCert

/-- Batch 13 certificates (17 records). -/
def batch13Certs : List FiveGateCert := [
  { label := "1639b1", N := 1639, rank := 2, p := 5, ap := -2, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 23, al2 := -9, l3 := 2, al3 := -1, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1639b1", N := 1639, rank := 2, p := 7, ap := -1, tam := 1, tors := 1, isom := 1, l1 := 5, al1 := -2, l2 := 3, al2 := -3, l3 := 3, al3 := -3, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1639b1", N := 1639, rank := 2, p := 13, ap := -5, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 3, al2 := -3, l3 := 2, al3 := -1, satDet := 8, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1641b1", N := 1641, rank := 2, p := 5, ap := -2, tam := 2, tors := 1, isom := 1, l1 := 11, al1 := -4, l2 := 2, al2 := -2, l3 := 13, al3 := -7, satDet := 4, vLp := 3, vReg := 3, ratioMod := 1, anom := false },
  { label := "1641b1", N := 1641, rank := 2, p := 7, ap := -2, tam := 2, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 31, al2 := -4, l3 := 5, al3 := -2, satDet := 5, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1641b1", N := 1641, rank := 2, p := 11, ap := -4, tam := 2, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 7, al2 := -2, l3 := 5, al3 := -2, satDet := 3, vLp := 3, vReg := 3, ratioMod := 1, anom := false },
  { label := "1642a1", N := 1642, rank := 2, p := 5, ap := -2, tam := 2, tors := 1, isom := 1, l1 := 7, al1 := -4, l2 := 3, al2 := -1, l3 := 7, al3 := -4, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1642a1", N := 1642, rank := 2, p := 7, ap := -4, tam := 2, tors := 1, isom := 1, l1 := 3, al1 := -1, l2 := 19, al2 := -6, l3 := 3, al3 := -1, satDet := 6, vLp := 3, vReg := 3, ratioMod := 1, anom := false },
  { label := "1653a1", N := 1653, rank := 2, p := 5, ap := -3, tam := 4, tors := 1, isom := 1, l1 := 7, al1 := -1, l2 := 13, al2 := -4, l3 := 7, al3 := -1, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1653a1", N := 1653, rank := 2, p := 7, ap := -1, tam := 4, tors := 1, isom := 1, l1 := 5, al1 := -3, l2 := 11, al2 := -5, l3 := 5, al3 := -3, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1653a1", N := 1653, rank := 2, p := 11, ap := -5, tam := 4, tors := 1, isom := 1, l1 := 7, al1 := -1, l2 := 17, al2 := -7, l3 := 7, al3 := -1, satDet := 8, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1653a1", N := 1653, rank := 2, p := 13, ap := -4, tam := 4, tors := 1, isom := 1, l1 := 5, al1 := -3, l2 := 7, al2 := -1, l3 := 5, al3 := -3, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1662a1", N := 1662, rank := 2, p := 7, ap := -2, tam := 4, tors := 1, isom := 1, l1 := 5, al1 := -4, l2 := 11, al2 := -5, l3 := 5, al3 := -4, satDet := 5, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1662a1", N := 1662, rank := 2, p := 11, ap := -5, tam := 4, tors := 1, isom := 1, l1 := 5, al1 := -4, l2 := 7, al2 := -2, l3 := 7, al3 := -2, satDet := 9, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1664n1", N := 1664, rank := 2, p := 5, ap := -3, tam := 4, tors := 1, isom := 1, l1 := 3, al1 := -3, l2 := 17, al2 := -7, l3 := 3, al3 := -3, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1664n1", N := 1664, rank := 2, p := 7, ap := -1, tam := 4, tors := 1, isom := 1, l1 := 5, al1 := -3, l2 := 3, al2 := -3, l3 := 3, al3 := -3, satDet := 5, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1664n1", N := 1664, rank := 2, p := 11, ap := -4, tam := 4, tors := 1, isom := 1, l1 := 3, al1 := -3, l2 := 17, al2 := -7, l3 := 3, al3 := -3, satDet := 6, vLp := 2, vReg := 2, ratioMod := 1, anom := false }
]

/-- Exact certificate count for batch 13. -/
theorem batch13_count : batch13Certs.length = 17 := rfl

/-- Kernel-checked verification for all 17 certificates in batch 13. -/
theorem batch13_verified : batch13Certs.all checkCert = true := by decide

end BSDCert
