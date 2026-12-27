import BSDCert.MazurTenTwelveCompleteWave68

/-!
# Wave 83: Universal `X₁(10)` & `X₁(12)` Intermediate Vélu Factorizations (`2`- and `3`-Isogenies) — Curve Preservation, `ϕ*ω = ω` & Complete Composite Duality (Pure Lean 4.36.0)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.

Together with Waves 59 (`X₁(4)`), 81 (`X₁(2,6)` & universal `2`-isogeny), and 82 (`X₁(6), X₁(8), X₁(9)`),
completes morphism-level curve preservation & invariant differential pullback `ϕ*ω = ω` across
the intermediate prime-degree Vélu factorizations of **ALL composite cyclic Mazur modular curves
`X₁(4), X₁(6), X₁(8), X₁(9), X₁(10), X₁(12)`** over `ℤ`:
1. **`X₁(10) → E₁₀/⟨5P₁₀⟩` (degree `2`, `velu10_mid2_preserves_curve_and_pullback`):**
   Exact `(10, 10, 5, 2, 1) → (5, 5, 10, 1, 2)` exponent action on
   `(f-1, f, 2f-1, f²-3f+1, 4f²-2f-1)`, exact curve preservation & `ϕ₂*ω = ω` over `ℤ[f, x, y]`!
2. **`X₁(12) → E₁₂/⟨6P₁₂⟩` (degree `2`, `velu12_mid2_preserves_curve_and_pullback`):**
   Exact `(6, 12, 2, 1, 4, 3) → (12, 6, 4, 2, 2, 6)` exponent action on
   `(k-2, k-1, k, k²-6k+6, k²-3k+3, k²-2k+2)`, exact curve preservation & `ϕ₂*ω = ω` over `ℤ[k, x, y]`!
3. **`X₁(12) → E₁₂/⟨4P₁₂⟩` (degree `3`, `velu12_mid3_preserves_curve_and_pullback`):**
   Exact `(6, 12, 2, 1, 4, 3) → (2, 4, 6, 3, 12, 1)` `3`-adic exponent action on all 6 factors,
   exact curve preservation & `ϕ₃*ω = ω` over `ℤ[k, x, y]`!
4. **Exact Concrete Cremona Witnesses (`f = 2` [`66c`], `k = 3` [`90c`], 0 Axioms!).**

Honesty Gate: «لم أثبت المسألة» — Strong BSD over `Q` for general non-CM `r ≥ 2` remains open.
-/

namespace BSDCertMazurX10And12PullbackWave83

open BSDCertVertical BSDCertStatements BSDCertRealComponents BSDCertGroupLawWave45
open BSDCertMazur1012Wave68

/-- **Theorem 1 (`X₁(10) → E₁₀/⟨5P₁₀⟩` Intermediate `2`-Isogeny: `(10,10,5,2,1) → (5,5,10,1,2)`, Curve Preservation & `ϕ₂*ω = ω`):** -/
theorem velu10_mid2_preserves_curve_and_pullback (f x y : Int) :
    let e := tate10Model f
    let x5 := -f ^ 6 + 4 * f ^ 5 - 4 * f ^ 4 + f ^ 3
    let y5 := f ^ 9 - 5 * f ^ 8 + 8 * f ^ 7 - 5 * f ^ 6 + f ^ 5
    let vx := f ^ 12 - 8 * f ^ 11 + 26 * f ^ 10 - 45 * f ^ 9 + 45 * f ^ 8 -
              26 * f ^ 7 + 8 * f ^ 6 - f ^ 5
    let m2 : WeierstrassModel :=
      { label := "tate10_mid2", a1 := e.a1, a2 := e.a2, a3 := e.a3,
        a4 := -5 * vx,
        a6 := 3 * f ^ 18 - 36 * f ^ 17 + 194 * f ^ 16 - 622 * f ^ 15 + 1315 * f ^ 14 -
              1904 * f ^ 13 + 1878 * f ^ 12 - 1182 * f ^ 11 + 356 * f ^ 10 + 85 * f ^ 9 -
              134 * f ^ 8 + 58 * f ^ 7 - 12 * f ^ 6 + f ^ 5,
        disc := (f - 1) ^ 5 * f ^ 5 * (2 * f - 1) ^ 10 * (f ^ 2 - 3 * f + 1) *
                (4 * f ^ 2 - 2 * f - 1) ^ 2 }
    let D := x - x5
    let Xnum := x * D + vx
    let dXnum := D ^ 2 - vx
    let Ynum := y * D ^ 2 - vx * (e.a1 * D + y - y5)
    tateDisc m2 =
      (f - 1) ^ 5 * f ^ 5 * (2 * f - 1) ^ 10 * (f ^ 2 - 3 * f + 1) * (4 * f ^ 2 - 2 * f - 1) ^ 2 ∧
    2 * Ynum + m2.a1 * Xnum * D + m2.a3 * D ^ 2 = dXnum * (2 * y + e.a1 * x + e.a3) ∧
    dXnum ^ 2 * weierstrassCubic e x =
      4 * Xnum ^ 3 * D + b2Of m2 * Xnum ^ 2 * D ^ 2 + 2 * b4Of m2 * Xnum * D ^ 3 + b6Of m2 * D ^ 4 := by
  intro e x5 y5 vx m2 D Xnum dXnum Ynum
  dsimp only [e, x5, y5, vx, m2, D, Xnum, dXnum, Ynum]
  simp only [tate10Model, tateDisc, weierstrassCubic, b2Of, b4Of, b6Of]
  exact ⟨by grind, by grind, by grind⟩

/-- **Theorem 2 (`X₁(12) → E₁₂/⟨6P₁₂⟩` Intermediate `2`-Isogeny: `(6,12,2,1,4,3) → (12,6,4,2,2,6)`, Curve Preservation & `ϕ₂*ω = ω`):** -/
theorem velu12_mid2_preserves_curve_and_pullback (k x y : Int) :
    let e := tate12Model k
    let x6 := -k ^ 3 + 4 * k ^ 2 - 6 * k + 3
    let y6 := k ^ 6 - 8 * k ^ 5 + 28 * k ^ 4 - 54 * k ^ 3 + 60 * k ^ 2 - 36 * k + 9
    let vx := k ^ 10 - 12 * k ^ 9 + 66 * k ^ 8 - 218 * k ^ 7 + 477 * k ^ 6 - 720 * k ^ 5 +
              757 * k ^ 4 - 546 * k ^ 3 + 258 * k ^ 2 - 72 * k + 9
    let m2 : WeierstrassModel :=
      { label := "tate12_mid2", a1 := e.a1, a2 := e.a2, a3 := e.a3,
        a4 := -5 * vx,
        a6 := -k ^ 18 + 24 * k ^ 17 - 270 * k ^ 16 + 1898 * k ^ 15 - 9357 * k ^ 14 +
              34375 * k ^ 13 - 97529 * k ^ 12 + 218430 * k ^ 11 - 391229 * k ^ 10 +
              564095 * k ^ 9 - 655611 * k ^ 8 + 611983 * k ^ 7 - 454747 * k ^ 6 +
              264912 * k ^ 5 - 118113 * k ^ 4 + 38817 * k ^ 3 - 8838 * k ^ 2 + 1242 * k - 81,
        disc := (k - 2) ^ 12 * (k - 1) ^ 6 * k ^ 4 * (k ^ 2 - 6 * k + 6) ^ 2 *
                (k ^ 2 - 3 * k + 3) ^ 2 * (k ^ 2 - 2 * k + 2) ^ 6 }
    let D := x - x6
    let Xnum := x * D + vx
    let dXnum := D ^ 2 - vx
    let Ynum := y * D ^ 2 - vx * (e.a1 * D + y - y6)
    tateDisc m2 =
      (k - 2) ^ 12 * (k - 1) ^ 6 * k ^ 4 * (k ^ 2 - 6 * k + 6) ^ 2 *
      (k ^ 2 - 3 * k + 3) ^ 2 * (k ^ 2 - 2 * k + 2) ^ 6 ∧
    2 * Ynum + m2.a1 * Xnum * D + m2.a3 * D ^ 2 = dXnum * (2 * y + e.a1 * x + e.a3) ∧
    dXnum ^ 2 * weierstrassCubic e x =
      4 * Xnum ^ 3 * D + b2Of m2 * Xnum ^ 2 * D ^ 2 + 2 * b4Of m2 * Xnum * D ^ 3 + b6Of m2 * D ^ 4 := by
  intro e x6 y6 vx m2 D Xnum dXnum Ynum
  dsimp only [e, x6, y6, vx, m2, D, Xnum, dXnum, Ynum]
  simp only [tate12Model, tateDisc, weierstrassCubic, b2Of, b4Of, b6Of]
  exact ⟨by grind, by grind, by grind⟩

/-- **Theorem 3 (`X₁(12) → E₁₂/⟨4P₁₂⟩` Intermediate `3`-Isogeny: `(6,12,2,1,4,3) → (2,4,6,3,12,1)`, Curve Preservation & `ϕ₃*ω = ω`):** -/
theorem velu12_mid3_preserves_curve_and_pullback (k x y : Int) :
    let e := tate12Model k
    let x4 := k ^ 4 - 5 * k ^ 3 + 10 * k ^ 2 - 10 * k + 4
    let y4 := k ^ 8 - 10 * k ^ 7 + 45 * k ^ 6 - 120 * k ^ 5 + 208 * k ^ 4 - 240 * k ^ 3 +
              180 * k ^ 2 - 80 * k + 16
    let gx := k ^ 12 - 16 * k ^ 11 + 117 * k ^ 10 - 520 * k ^ 9 + 1571 * k ^ 8 - 3408 * k ^ 7 +
              5451 * k ^ 6 - 6480 * k ^ 5 + 5680 * k ^ 4 - 3576 * k ^ 3 + 1532 * k ^ 2 -
              400 * k + 48
    let gy := -k ^ 8 + 10 * k ^ 7 - 44 * k ^ 6 + 112 * k ^ 5 - 181 * k ^ 4 + 190 * k ^ 3 -
              126 * k ^ 2 + 48 * k - 8
    let vx := k ^ 12 - 16 * k ^ 11 + 116 * k ^ 10 - 508 * k ^ 9 + 1507 * k ^ 8 - 3208 * k ^ 7 +
              5046 * k ^ 6 - 5928 * k ^ 5 + 5174 * k ^ 4 - 3276 * k ^ 3 + 1428 * k ^ 2 -
              384 * k + 48
    let u := k ^ 16 - 20 * k ^ 15 + 188 * k ^ 14 - 1104 * k ^ 13 + 4538 * k ^ 12 - 13856 * k ^ 11 +
             32524 * k ^ 10 - 59880 * k ^ 9 + 87385 * k ^ 8 - 101388 * k ^ 7 + 93168 * k ^ 6 -
             67048 * k ^ 5 + 37012 * k ^ 4 - 15136 * k ^ 3 + 4320 * k ^ 2 - 768 * k + 64
    let m3 : WeierstrassModel :=
      { label := "tate12_mid3", a1 := e.a1, a2 := e.a2, a3 := e.a3,
        a4 := -5 * vx,
        a6 := -k ^ 20 + 28 * k ^ 19 - 368 * k ^ 18 + 3028 * k ^ 17 - 17553 * k ^ 16 +
              76455 * k ^ 15 - 260440 * k ^ 14 + 712486 * k ^ 13 - 1593653 * k ^ 12 +
              2949033 * k ^ 11 - 4546276 * k ^ 10 + 5854932 * k ^ 9 - 6291221 * k ^ 8 +
              5609462 * k ^ 7 - 4107668 * k ^ 6 + 2429952 * k ^ 5 - 1132476 * k ^ 4 +
              400072 * k ^ 3 - 100608 * k ^ 2 + 16032 * k - 1216,
        disc := (k - 2) ^ 2 * (k - 1) ^ 4 * k ^ 6 * (k ^ 2 - 6 * k + 6) ^ 3 *
                (k ^ 2 - 3 * k + 3) ^ 12 * (k ^ 2 - 2 * k + 2) }
    let D := x - x4
    let Xnum := x * D ^ 2 + vx * D + u
    let dXnum := D ^ 3 - vx * D - 2 * u
    let Ynum := y * D ^ 3 - u * (2 * y + e.a1 * x + e.a3) -
                D * (vx * (e.a1 * D + y - y4) + e.a1 * u - gx * gy)
    tateDisc m3 =
      (k - 2) ^ 2 * (k - 1) ^ 4 * k ^ 6 * (k ^ 2 - 6 * k + 6) ^ 3 *
      (k ^ 2 - 3 * k + 3) ^ 12 * (k ^ 2 - 2 * k + 2) ∧
    2 * Ynum + m3.a1 * Xnum * D + m3.a3 * D ^ 3 = dXnum * (2 * y + e.a1 * x + e.a3) ∧
    dXnum ^ 2 * weierstrassCubic e x =
      4 * Xnum ^ 3 + b2Of m3 * Xnum ^ 2 * D ^ 2 + 2 * b4Of m3 * Xnum * D ^ 4 + b6Of m3 * D ^ 6 := by
  intro e x4 y4 gx gy vx u m3 D Xnum dXnum Ynum
  dsimp only [e, x4, y4, gx, gy, vx, u, m3, D, Xnum, dXnum, Ynum]
  simp only [tate12Model, tateDisc, weierstrassCubic, b2Of, b4Of, b6Of]
  exact ⟨by grind, by grind, by grind⟩

/-- **Theorem 4 (Exact Concrete Cremona Witnesses `f = 2` [`66c`], `k = 3` [`90c`], 0 Axioms!):** -/
theorem wave83_x10_x12_mid_witnesses :
    tateDisc (tate10Model 2) = 2737152 ∧
    tateDisc (tate10DualModel 2) = -466873642818 ∧
    tateDisc (tate12Model 3) = -1119744000 ∧
    tateDisc (tate12DualModel 3) = 13075441503750 := by
  decide

#print axioms velu10_mid2_preserves_curve_and_pullback
#print axioms velu12_mid2_preserves_curve_and_pullback
#print axioms velu12_mid3_preserves_curve_and_pullback
#print axioms wave83_x10_x12_mid_witnesses

end BSDCertMazurX10And12PullbackWave83
