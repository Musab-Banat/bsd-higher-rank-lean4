import BSDCert.Core

/-!
# BSD 5-Gate Certificate Batch 02

Rows 18..34 of 266 (17 certificates).
Pure Lean 4.36.0 kernel verification via `by decide` (zero `native_decide`).
-/

namespace BSDCert

/-- Batch 02 certificates (17 records). -/
def batch02Certs : List FiveGateCert := [
  { label := "446d1", N := 446, rank := 2, p := 13, ap := -6, tam := 2, tors := 1, isom := 1, l1 := 11, al1 := -5, l2 := 3, al2 := -3, l3 := 3, al3 := -3, satDet := 11, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "446d1", N := 446, rank := 2, p := 23, ap := -5, tam := 2, tors := 1, isom := 1, l1 := 3, al1 := -3, l2 := 11, al2 := -5, l3 := 3, al3 := -3, satDet := 19, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "563a1", N := 563, rank := 2, p := 7, ap := -5, tam := 1, tors := 1, isom := 1, l1 := 3, al1 := -1, l2 := 13, al2 := 2, l3 := 3, al3 := -1, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "563a1", N := 563, rank := 2, p := 11, ap := -4, tam := 1, tors := 1, isom := 1, l1 := 5, al1 := -4, l2 := 2, al2 := -1, l3 := 2, al3 := -1, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "563a1", N := 563, rank := 2, p := 13, ap := 2, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 5, al2 := -4, l3 := 2, al3 := -1, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "563a1", N := 563, rank := 2, p := 17, ap := -3, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 5, al2 := -4, l3 := 2, al3 := -1, satDet := 12, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "563a1", N := 563, rank := 2, p := 19, ap := -3, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 7, al2 := -5, l3 := 2, al3 := -1, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "563a1", N := 563, rank := 2, p := 23, ap := -3, tam := 1, tors := 1, isom := 1, l1 := 5, al1 := -4, l2 := 2, al2 := -1, l3 := 2, al3 := -1, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "571b1", N := 571, rank := 2, p := 5, ap := -2, tam := 1, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 2, al2 := -2, l3 := 3, al3 := -2, satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "571b1", N := 571, rank := 2, p := 7, ap := -4, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 13, al2 := -5, l3 := 3, al3 := -2, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "571b1", N := 571, rank := 2, p := 11, ap := -3, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 3, al2 := -2, l3 := 5, al3 := -2, satDet := 10, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "571b1", N := 571, rank := 2, p := 13, ap := -5, tam := 1, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 2, al2 := -2, l3 := 3, al3 := -2, satDet := 5, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "571b1", N := 571, rank := 2, p := 17, ap := -2, tam := 1, tors := 1, isom := 1, l1 := 7, al1 := -4, l2 := 2, al2 := -2, l3 := 3, al3 := -2, satDet := 15, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "571b1", N := 571, rank := 2, p := 19, ap := -2, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 3, al2 := -2, l3 := 3, al3 := -2, satDet := 5, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "571b1", N := 571, rank := 2, p := 23, ap := -8, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 29, al2 := 5, l3 := 3, al3 := -2, satDet := 9, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "643a1", N := 643, rank := 2, p := 5, ap := -2, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 7, al2 := -3, l3 := 2, al3 := -1, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "643a1", N := 643, rank := 2, p := 7, ap := -3, tam := 1, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 17, al2 := -4, l3 := 3, al3 := -2, satDet := 6, vLp := 2, vReg := 2, ratioMod := 1, anom := false }
]

/-- Exact certificate count for batch 02. -/
theorem batch02_count : batch02Certs.length = 17 := rfl

/-- Kernel-checked verification for all 17 certificates in batch 02. -/
theorem batch02_verified : batch02Certs.all checkCert = true := by decide

end BSDCert
