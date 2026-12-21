import BSDCert.Core

/-!
# BSD 5-Gate Certificate Batch 09

Rows 137..153 of 308 (17 certificates).
Pure Lean 4.36.0 kernel verification via `by decide` (zero `native_decide`).
-/

namespace BSDCert

/-- Batch 09 certificates (17 records). -/
def batch09Certs : List FiveGateCert := [
  { label := "1147a1", N := 1147, rank := 2, p := 13, ap := -2, tam := 2, tors := 1, isom := 1, l1 := 43, al1 := 6, l2 := 5, al2 := -2, l3 := 5, al3 := -2, satDet := 7, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1171a1", N := 1171, rank := 2, p := 5, ap := -1, tam := 1, tors := 1, isom := 1, l1 := 7, al1 := -1, l2 := 13, al2 := -6, l3 := 7, al3 := -1, satDet := 1, vLp := 3, vReg := 3, ratioMod := 1, anom := false },
  { label := "1171a1", N := 1171, rank := 2, p := 7, ap := -1, tam := 1, tors := 1, isom := 1, l1 := 13, al1 := -6, l2 := 5, al2 := -1, l3 := 5, al3 := -1, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1171a1", N := 1171, rank := 2, p := 11, ap := -3, tam := 1, tors := 1, isom := 1, l1 := 7, al1 := -1, l2 := 5, al2 := -1, l3 := 7, al3 := -1, satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1171a1", N := 1171, rank := 2, p := 13, ap := -6, tam := 1, tors := 1, isom := 1, l1 := 5, al1 := -1, l2 := 7, al2 := -1, l3 := 5, al3 := -1, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1246c1", N := 1246, rank := 2, p := 5, ap := -3, tam := 4, tors := 1, isom := 1, l1 := 19, al1 := -7, l2 := 13, al2 := -6, l3 := 43, al3 := -7, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1309b1", N := 1309, rank := 2, p := 5, ap := -3, tam := 4, tors := 1, isom := 1, l1 := 23, al1 := -3, l2 := 2, al2 := -2, l3 := 23, al3 := -3, satDet := 4, vLp := 3, vReg := 3, ratioMod := 1, anom := false },
  { label := "1309b1", N := 1309, rank := 2, p := 13, ap := -6, tam := 4, tors := 1, isom := 1, l1 := 3, al1 := -1, l2 := 2, al2 := -2, l3 := 3, al3 := -1, satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1324a1", N := 1324, rank := 2, p := 5, ap := -3, tam := 3, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 13, al2 := -6, l3 := 3, al3 := -2, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1324a1", N := 1324, rank := 2, p := 7, ap := -4, tam := 3, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 11, al2 := -2, l3 := 3, al3 := -2, satDet := 6, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1324a1", N := 1324, rank := 2, p := 11, ap := -2, tam := 3, tors := 1, isom := 1, l1 := 7, al1 := -4, l2 := 3, al2 := -2, l3 := 7, al3 := -4, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1324a1", N := 1324, rank := 2, p := 13, ap := -6, tam := 3, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 7, al2 := -4, l3 := 3, al3 := -2, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1325e1", N := 1325, rank := 2, p := 7, ap := -3, tam := 3, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 11, al2 := -5, l3 := 3, al3 := -2, satDet := 5, vLp := 3, vReg := 3, ratioMod := 1, anom := false },
  { label := "1325e1", N := 1325, rank := 2, p := 11, ap := -5, tam := 3, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 3, al2 := -2, l3 := 7, al3 := -3, satDet := 5, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1325e1", N := 1325, rank := 2, p := 13, ap := -6, tam := 3, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 2, al2 := -2, l3 := 3, al3 := -2, satDet := 10, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1431a1", N := 1431, rank := 2, p := 5, ap := -3, tam := 3, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 13, al2 := -6, l3 := 2, al3 := -1, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1431a1", N := 1431, rank := 2, p := 7, ap := -4, tam := 3, tors := 1, isom := 1, l1 := 5, al1 := -3, l2 := 29, al2 := 8, l3 := 5, al3 := -3, satDet := 6, vLp := 2, vReg := 2, ratioMod := 1, anom := false }
]

/-- Exact certificate count for batch 09. -/
theorem batch09_count : batch09Certs.length = 17 := rfl

/-- Kernel-checked verification for all 17 certificates in batch 09. -/
theorem batch09_verified : batch09Certs.all checkCert = true := by decide

end BSDCert
