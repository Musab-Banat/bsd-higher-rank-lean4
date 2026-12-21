import BSDCert.Core

/-!
# BSD 5-Gate Certificate Batch 16

Rows 256..266 of 266 (11 certificates).
Pure Lean 4.36.0 kernel verification via `by decide` (zero `native_decide`).
-/

namespace BSDCert

/-- Batch 16 certificates (11 records). -/
def batch16Certs : List FiveGateCert := [
  { label := "1873a1", N := 1873, rank := 2, p := 7, ap := -4, tam := 1, tors := 1, isom := 1, l1 := 5, al1 := -2, l2 := 23, al2 := -3, l3 := 5, al3 := -2, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1887a1", N := 1887, rank := 2, p := 5, ap := -3, tam := 2, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 13, al2 := -4, l3 := 2, al3 := -1, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1887a1", N := 1887, rank := 2, p := 7, ap := -1, tam := 2, tors := 1, isom := 1, l1 := 5, al1 := -3, l2 := 41, al2 := 2, l3 := 5, al3 := -3, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1888a1", N := 1888, rank := 2, p := 5, ap := -3, tam := 2, tors := 1, isom := 1, l1 := 17, al1 := -6, l2 := 3, al2 := -1, l3 := 17, al3 := -6, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1888a1", N := 1888, rank := 2, p := 7, ap := -5, tam := 2, tors := 1, isom := 1, l1 := 3, al1 := -1, l2 := 19, al2 := -1, l3 := 3, al3 := -1, satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1907a1", N := 1907, rank := 2, p := 5, ap := -2, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 7, al2 := -2, l3 := 2, al3 := -1, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1907a1", N := 1907, rank := 2, p := 7, ap := -2, tam := 1, tors := 1, isom := 1, l1 := 5, al1 := -2, l2 := 11, al2 := -5, l3 := 5, al3 := -2, satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "1907a1", N := 1907, rank := 2, p := 11, ap := -5, tam := 1, tors := 1, isom := 1, l1 := 5, al1 := -2, l2 := 2, al2 := -1, l3 := 2, al3 := -1, satDet := 6, vLp := 3, vReg := 3, ratioMod := 1, anom := false },
  { label := "1907a1", N := 1907, rank := 2, p := 13, ap := -5, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 5, al2 := -2, l3 := 2, al3 := -1, satDet := 1, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "5077a1", N := 5077, rank := 3, p := 5, ap := -4, tam := 1, tors := 1, isom := 1, l1 := 3, al1 := -3, l2 := 2, al2 := -2, l3 := 3, al3 := -3, satDet := 2, vLp := 3, vReg := 1, ratioMod := 1, anom := true },
  { label := "5077a1", N := 5077, rank := 3, p := 7, ap := -4, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 3, al2 := -3, l3 := 3, al3 := -3, satDet := 2, vLp := 3, vReg := 3, ratioMod := 1, anom := false }
]

/-- Exact certificate count for batch 16. -/
theorem batch16_count : batch16Certs.length = 11 := rfl

/-- Kernel-checked verification for all 11 certificates in batch 16. -/
theorem batch16_verified : batch16Certs.all checkCert = true := by decide

end BSDCert
