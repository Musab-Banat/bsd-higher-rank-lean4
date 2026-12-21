import BSDCert.Core

/-!
# BSD 5-Gate Certificate Batch 01

Rows 1..17 of 308 (17 certificates).
Pure Lean 4.36.0 kernel verification via `by decide` (zero `native_decide`).
-/

namespace BSDCert

/-- Batch 01 certificates (17 records). -/
def batch01Certs : List FiveGateCert := [
  { label := "389a1", N := 389, rank := 2, p := 5, ap := -3, tam := 1, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 2, al2 := -2, l3 := 3, al3 := -2, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "389a1", N := 389, rank := 2, p := 7, ap := -5, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 23, al2 := -4, l3 := 3, al3 := -2, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "389a1", N := 389, rank := 2, p := 11, ap := -4, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 3, al2 := -2, l3 := 13, al3 := -3, satDet := 8, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "389a1", N := 389, rank := 2, p := 13, ap := -3, tam := 1, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 2, al2 := -2, l3 := 3, al3 := -2, satDet := 7, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "389a1", N := 389, rank := 2, p := 17, ap := -6, tam := 1, tors := 1, isom := 1, l1 := 5, al1 := -3, l2 := 2, al2 := -2, l3 := 3, al3 := -2, satDet := 8, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "389a1", N := 389, rank := 2, p := 19, ap := 5, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 3, al2 := -2, l3 := 3, al3 := -2, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "389a1", N := 389, rank := 2, p := 23, ap := -4, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 5, al2 := -3, l3 := 3, al3 := -2, satDet := 20, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "389a1", N := 389, rank := 2, p := 29, ap := -6, tam := 1, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 2, al2 := -2, l3 := 3, al3 := -2, satDet := 26, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "433a1", N := 433, rank := 2, p := 7, ap := -3, tam := 1, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 13, al2 := -5, l3 := 3, al3 := -2, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "433a1", N := 433, rank := 2, p := 11, ap := -4, tam := 1, tors := 1, isom := 1, l1 := 5, al1 := -4, l2 := 2, al2 := -1, l3 := 2, al3 := -1, satDet := 7, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "433a1", N := 433, rank := 2, p := 13, ap := -5, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 5, al2 := -4, l3 := 2, al3 := -1, satDet := 1, vLp := 3, vReg := 3, ratioMod := 1, anom := false },
  { label := "433a1", N := 433, rank := 2, p := 17, ap := -3, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 3, al2 := -2, l3 := 2, al3 := -1, satDet := 11, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "433a1", N := 433, rank := 2, p := 19, ap := -4, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 3, al2 := -2, l3 := 2, al3 := -1, satDet := 6, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "433a1", N := 433, rank := 2, p := 23, ap := 8, tam := 1, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 2, al2 := -1, l3 := 2, al3 := -1, satDet := 17, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "433a1", N := 433, rank := 2, p := 29, ap := 2, tam := 1, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 2, al2 := -1, l3 := 2, al3 := -1, satDet := 24, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "446d1", N := 446, rank := 2, p := 7, ap := -4, tam := 2, tors := 1, isom := 1, l1 := 5, al1 := -4, l2 := 3, al2 := -3, l3 := 3, al3 := -3, satDet := 6, vLp := 3, vReg := 3, ratioMod := 1, anom := false },
  { label := "446d1", N := 446, rank := 2, p := 11, ap := -5, tam := 2, tors := 1, isom := 1, l1 := 3, al1 := -3, l2 := 29, al2 := -3, l3 := 3, al3 := -3, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false }
]

/-- Exact certificate count for batch 01. -/
theorem batch01_count : batch01Certs.length = 17 := rfl

/-- Kernel-checked verification for all 17 certificates in batch 01. -/
theorem batch01_verified : batch01Certs.all checkCert = true := by decide

end BSDCert
