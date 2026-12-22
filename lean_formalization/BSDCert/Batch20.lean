import BSDCert.Core

/-!
# BSD 5-Gate Certificate Batch 20 (Wave 8)

Rows 309..323 of 323 (15 certificates: 2 non-anomalous Tamagawa-pole v_5(tam)=1
certificates [3073b1@5, 4069b1@5] + 13 Wave8X rank-2 certificates [2059a1..2181a1]).
Pure Lean 4.36.0 kernel verification via `by decide` (zero `native_decide`, zero `sorryAx`).
Oracle provenance: `vLp` and `vReg` computed via PARI/GP `ellpadicL` / `ellpadicregulator`;
all finite arithmetic gates (`ap`, `al1..al3`, Legendre, `u3`, `vtam`) independently
cross-checked in pure Python (zero PARI/GP). Conditional on BCS/Schneider for `Sha[p^inf]=0`.
STATUS: UNCOMPILED_LOCALLY (pending GitHub Actions CI on Lean 4.36.0).
-/

namespace BSDCert

/-- Batch 20 certificates (15 records). -/
def batch20Certs : List FiveGateCert := [
  { label := "3073b1", N := 3073, rank := 2, p := 5, ap := -2, tam := 5, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 13, al2 := -4, l3 := 2, al3 := -1, satDet := 4, vLp := 3, vReg := 2, ratioMod := 1, anom := false },
  { label := "4069b1", N := 4069, rank := 2, p := 5, ap := -3, tam := 5, tors := 1, isom := 1, l1 := 7, al1 := -1, l2 := 2, al2 := -2, l3 := 7, al3 := -1, satDet := 1, vLp := 2, vReg := 1, ratioMod := 1, anom := false },
  { label := "2059a1", N := 2059, rank := 2, p := 5, ap := -1, tam := 1, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 2, al2 := -2, l3 := 3, al3 := -2, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2089e1", N := 2089, rank := 2, p := 5, ap := -3, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 7, al2 := -2, l3 := 2, al3 := -1, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2089e1", N := 2089, rank := 2, p := 7, ap := -2, tam := 1, tors := 1, isom := 1, l1 := 5, al1 := -3, l2 := 3, al2 := -3, l3 := 3, al3 := -3, satDet := 6, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2103b1", N := 2103, rank := 2, p := 5, ap := -2, tam := 2, tors := 1, isom := 1, l1 := 7, al1 := -1, l2 := 17, al2 := -3, l3 := 7, al3 := -1, satDet := 3, vLp := 3, vReg := 3, ratioMod := 1, anom := false },
  { label := "2103b1", N := 2103, rank := 2, p := 7, ap := -1, tam := 2, tors := 1, isom := 1, l1 := 5, al1 := -2, l2 := 17, al2 := -3, l3 := 5, al3 := -2, satDet := 5, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2117a1", N := 2117, rank := 2, p := 7, ap := -2, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 17, al2 := -3, l3 := 3, al3 := -2, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2123a1", N := 2123, rank := 2, p := 5, ap := -2, tam := 1, tors := 1, isom := 1, l1 := 23, al1 := 3, l2 := 2, al2 := -2, l3 := 23, al3 := 3, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2123a1", N := 2123, rank := 2, p := 7, ap := -2, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -2, l2 := 13, al2 := -5, l3 := 5, al3 := -2, satDet := 3, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2146a1", N := 2146, rank := 2, p := 5, ap := -1, tam := 4, tors := 1, isom := 1, l1 := 7, al1 := -4, l2 := 3, al2 := -1, l3 := 7, al3 := -4, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2152a1", N := 2152, rank := 2, p := 5, ap := -3, tam := 4, tors := 1, isom := 1, l1 := 3, al1 := -2, l2 := 7, al2 := -2, l3 := 3, al3 := -2, satDet := 2, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2173a1", N := 2173, rank := 2, p := 5, ap := -2, tam := 2, tors := 1, isom := 1, l1 := 2, al1 := 1, l2 := 3, al2 := -1, l3 := 2, al3 := 1, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2173a1", N := 2173, rank := 2, p := 7, ap := -4, tam := 2, tors := 1, isom := 1, l1 := 3, al1 := -1, l2 := 19, al2 := 1, l3 := 3, al3 := -1, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false },
  { label := "2181a1", N := 2181, rank := 2, p := 5, ap := -3, tam := 1, tors := 1, isom := 1, l1 := 2, al1 := -1, l2 := 7, al2 := -2, l3 := 2, al3 := -1, satDet := 4, vLp := 2, vReg := 2, ratioMod := 1, anom := false }
]

/-- Exact certificate count for batch 20. -/
theorem batch20_count : batch20Certs.length = 15 := rfl

/-- Kernel-checked verification for all 15 certificates in batch 20. -/
theorem batch20_verified : batch20Certs.all checkCert = true := by decide

end BSDCert
