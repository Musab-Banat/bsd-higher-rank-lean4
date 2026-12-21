import BSDCert.Core

/-!
# BSD 5-Gate Certificate Batch 17

Rows 273..289 of 308 (17 certificates).
Pure Lean 4.36.0 kernel verification via `by decide` (zero `native_decide`).
-/

namespace BSDCert

/-- Batch 17 certificates (17 records). -/
def batch17Certs : List FiveGateCert := [
  { label := "1913a1", N := 1913, rank := 2, p := 13, ap := -4, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := 1, l2 := 5, al2 := -4, l3 := 2, al3 := 1, satDet := 12, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1917c1", N := 1917, rank := 2, p := 5, ap := -2, tam := 3, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 17, al2 := -3, l3 := 2, al3 := -1, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1917c1", N := 1917, rank := 2, p := 7, ap := -4, tam := 3, tors := 1, isom := 1, l1 := 5, al1 := -2, l2 := 13, al2 := -2, l3 := 5, al3 := -2, satDet := 4, vLp := 3, vReg := 3, ratioMod := 1, anom := false },
  { label := "1917c1", N := 1917, rank := 2, p := 11, ap := -6, tam := 3, tors := 1, isom := 1, l1 := 5, al1 := -2, l2 := 2, al2 := -1, l3 := 2, al3 := -1, satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1933a1", N := 1933, rank := 2, p := 5, ap := -2, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 13, al2 := 1, l3 := 2, al3 := -1, satDet := 3, vLp := 3, vReg := 3, ratioMod := 1, anom := false },
  { label := "1933a1", N := 1933, rank := 2, p := 11, ap := -4, tam := 1, tors := 1, isom := 1, l1 := 5, al1 := -2, l2 := 2, al2 := -1, l3 := 2, al3 := -1, satDet := 8, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1952b1", N := 1952, rank := 2, p := 5, ap := -3, tam := 4, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 23, al2 := 1, l3 := 3, al3 := -2, satDet := 3, vLp := 3, vReg := 3, ratioMod := 1, anom := false },
  { label := "1952b1", N := 1952, rank := 2, p := 7, ap := -1, tam := 4, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 17, al2 := -4, l3 := 3, al3 := -2, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1957a1", N := 1957, rank := 2, p := 7, ap := -1, tam := 5, tors := 1, isom := 1, l1 := 3, al1 := -1, l2 := 59, al2 := 10, l3 := 3, al3 := -1, satDet := 3, vLp := 3, vReg := 3, ratioMod := 1, anom := false },
  { label := "1957a1", N := 1957, rank := 2, p := 11, ap := -4, tam := 5, tors := 1, isom := 1, l1 := 5, al1 := -4, l2 := 2, al2 := 1, l3 := 2, al3 := 1, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1957b1", N := 1957, rank := 2, p := 7, ap := -5, tam := 1, tors := 1, isom := 1, l1 := 3, al1 := -1, l2 := 29, al2 := -6, l3 := 3, al3 := -1, satDet := 5, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1964a1", N := 1964, rank := 2, p := 5, ap := -2, tam := 3, tors := 1, isom := 1, l1 := 3, al1 := -3, l2 := 7, al2 := -2, l3 := 3, al3 := -3, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1964a1", N := 1964, rank := 2, p := 7, ap := -2, tam := 3, tors := 1, isom := 1, l1 := 5, al1 := -2, l2 := 3, al2 := -3, l3 := 3, al3 := -3, satDet := 4, vLp := 3, vReg := 3, ratioMod := 1, anom := false },
  { label := "2006d1", N := 2006, rank := 2, p := 5, ap := -1, tam := 4, tors := 1, isom := 1, l1 := 19, al1 := -7, l2 := 3, al2 := -1, l3 := 23, al3 := -2, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2006d1", N := 2006, rank := 2, p := 7, ap := -5, tam := 4, tors := 1, isom := 1, l1 := 3, al1 := -1, l2 := 5, al2 := -1, l3 := 3, al3 := -1, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2007a1", N := 2007, rank := 2, p := 5, ap := -3, tam := 4, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 13, al2 := -4, l3 := 2, al3 := -1, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2007a1", N := 2007, rank := 2, p := 7, ap := -4, tam := 4, tors := 1, isom := 1, l1 := 5, al1 := -3, l2 := 19, al2 := -8, l3 := 5, al3 := -3, satDet := 6, vLp := 2, vReg := 2, ratioMod := 1, anom := false }
]

/-- Exact certificate count for batch 17. -/
theorem batch17_count : batch17Certs.length = 17 := rfl

/-- Kernel-checked verification for all 17 certificates in batch 17. -/
theorem batch17_verified : batch17Certs.all checkCert = true := by decide

end BSDCert
