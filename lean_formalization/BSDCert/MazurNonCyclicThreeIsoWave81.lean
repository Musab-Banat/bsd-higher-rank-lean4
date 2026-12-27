import BSDCert.MazurNonCyclicChainWave74

/-!
# Wave 81: Universal `X₁(2,6) → X₁(2,2)` Vélu `3`-Isogeny (Full Curve Preservation, `ϕ₃*ω = ω` Pullback & `(2,6,2,6,2)↔(6,2,6,2,6)` Duality) + Universal Vélu `2`-Isogeny Pullback (Pure Lean 4.36.0)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.

1. **Universal `X₁(2,6)` Vélu `3`-Isogeny Quotient `tate26Dual3Model v = E₂₆(v) / ⟨2P₆⟩`:**
   - Exact **`(2, 6, 2, 6, 2) ↔ (6, 2, 6, 2, 6)`** exponent-swap discriminant duality:
     `Δ(E₂₆(v)) = (64 (v-3) (v-1)³ v (v+1)³ (v+3))²` ↔ `Δ(E'₂₆(v)) = (64 (v-3)³ (v-1) v³ (v+1) (v+3)³)²`!
   - **Complete linear splitting** of `4 f_w(x)` over `ℤ[v]` (so `E'₂₆(v) ∈ X₁(2,2)`!) and
     **universal `sturmRootCount = 3` (`c∞ = 2` ALWAYS!)** for every non-singular `v : ℤ`!
   - **Exact Vélu `3`-isogeny differential pullback `ϕ₃*ω = ω` AND curve preservation**
     identically over `ℤ[v, x, y]`!
2. **Universal Vélu `2`-Isogeny Differential Pullback & Curve Preservation (`velu2_preserves_curve_and_pullback`):**
   For **EVERY** `A, B, x, y : ℤ`, `X = (x²+Ax+B)/x`, `Y = y(x²-B)/x²`, `dX/dx = (x²-B)/x²`
   satisfies `ϕ₂*ω = ω` and maps `y² = x³ + Ax² + Bx` identically onto `velu2AtZero A B`!
   Unifies EVERY arrow of `X₁(2,8) → X₁(2,4) → X₁(2,2)` (Wave 74) at the differential-form level!
3. **Exact Concrete Cremona Witness (`30a2 → 30a6`, `ℤ/2×ℤ/6 → ℤ/2×ℤ/2`, 0 Axioms!):**
   `tate26Model 2` (`2¹² · 72900 = 298598400`) → `tate26Dual3Model 2` (`2¹² · 9000000 = 36864000000`).

Honesty Gate: «لم أثبت المسألة» — Strong BSD over `Q` for general non-CM `r ≥ 2` remains open.
-/

namespace BSDCertMazurNonCyclicThreeIsoWave81

open BSDCertVertical BSDCertStatements BSDCertRealComponents BSDCertGroupLawWave45
open BSDCertMazurNonCyclicWave70 BSDCertMazurNonCyclicChainWave74

/-- Universal Vélu `3`-isogenous quotient `E₂₆(v) / ⟨2P₆⟩` inside `X₁(2,2)`. -/
def tate26Dual3Model (v : Int) : WeierstrassModel :=
  let e := tate26Model v
  { label := "tate26_dual3",
    a1 := e.a1, a2 := e.a2, a3 := e.a3,
    a4 := -80 * v ^ 6 - 80 * v ^ 4 + 400 * v ^ 2 - 240,
    a6 := -64 * v ^ 10 - 256 * v ^ 8 + 1152 * v ^ 6 - 5376 * v ^ 4 + 8640 * v ^ 2 - 4096,
    disc := (64 * (v - 3) ^ 3 * (v - 1) * v ^ 3 * (v + 1) * (v + 3) ^ 3) ^ 2 }

/-- **Theorem 1 (Exact `(2,6,2,6,2) ↔ (6,2,6,2,6)` Duality & Complete `ℤ[v]` Splitting):** -/
theorem tate26_dual3_disc_and_splitting (v : Int) :
    tateDisc (tate26Dual3Model v) =
      (64 * (v - 3) ^ 3 * (v - 1) * v ^ 3 * (v + 1) * (v + 3) ^ 3) ^ 2 ∧
    (∀ x : Int, weierstrassCubic (tate26Dual3Model v) x =
      4 * (x - (8 * v ^ 3 + 12 * v ^ 2 - 20)) *
          (x + (8 * v ^ 3 - 12 * v ^ 2 + 20)) *
          (x + (v ^ 4 + 6 * v ^ 2 - 7))) := by
  simp only [tate26Dual3Model, tate26Model, tateDisc, weierstrassCubic, b2Of, b4Of, b6Of]
  exact ⟨by grind, fun x => by grind⟩

/-- **Theorem 2 (Universal `c∞ = 2` Sturm Corollary on `E₂₆(v) / ⟨2P₆⟩`):** -/
theorem tate26_dual3_always_two_real_components (v : Int) (hne : tateDisc (tate26Dual3Model v) ≠ 0) :
    sturmRootCount (tate26Dual3Model v) = 3 := by
  apply sturm_root_count_eq_three_of_pos_disc
  have hd : tateDisc (tate26Dual3Model v) =
      (64 * (v - 3) ^ 3 * (v - 1) * v ^ 3 * (v + 1) * (v + 3) ^ 3) ^ 2 :=
    (tate26_dual3_disc_and_splitting v).1
  rw [hd] at hne ⊢
  let s := 64 * (v - 3) ^ 3 * (v - 1) * v ^ 3 * (v + 1) * (v + 3) ^ 3
  have hs : s ≠ 0 := by intro h0; apply hne; show s ^ 2 = 0; rw [h0]; decide
  have hsq : s ^ 2 = s * s := by grind
  change s ^ 2 > 0
  rw [hsq]
  by_cases hp : s > 0
  · exact Int.mul_pos hp hp
  · have hn : -s > 0 := by omega
    have hmul : (-s) * (-s) > 0 := Int.mul_pos hn hn
    have heq : (-s) * (-s) = s * s := by grind
    omega

/-- **Theorem 3 (Universal `X₁(2,6)` Vélu `3`-Isogeny Curve Preservation & Differential Pullback `ϕ₃*ω = ω`):** -/
theorem velu26_3_preserves_curve_and_pullback (v x y : Int) :
    let e := tate26Model v
    let e' := tate26Dual3Model v
    let x2 := 8 * v ^ 2 - 8
    let y2 := 8 * v ^ 4 - 16 * v ^ 2 + 8
    let gx := 16 * v ^ 6 - 48 * v ^ 4 + 48 * v ^ 2 - 16
    let gy := -8 * v ^ 4 + 16 * v ^ 2 - 8
    let vx := 16 * v ^ 6 + 16 * v ^ 4 - 80 * v ^ 2 + 48
    let u := 64 * v ^ 8 - 256 * v ^ 6 + 384 * v ^ 4 - 256 * v ^ 2 + 64
    let D := x - x2
    let Xnum := x * D ^ 2 + vx * D + u
    let dXnum := D ^ 3 - vx * D - 2 * u
    let Ynum := y * D ^ 3 - u * (2 * y + e.a1 * x + e.a3) -
                D * (vx * (e.a1 * D + y - y2) + e.a1 * u - gx * gy)
    -- 1. Invariant differential pullback `ϕ₃*ω = ω`: `2Y' + a₁X' + a₃ = (dX/dx)(2y + a₁x + a₃)`
    2 * Ynum + e'.a1 * Xnum * D + e'.a3 * D ^ 3 = dXnum * (2 * y + e.a1 * x + e.a3) ∧
    -- 2. Exact morphism curve preservation over `ℤ[v, x]`!
    dXnum ^ 2 * weierstrassCubic e x =
      4 * Xnum ^ 3 + b2Of e' * Xnum ^ 2 * D ^ 2 + 2 * b4Of e' * Xnum * D ^ 4 + b6Of e' * D ^ 6 := by
  intro e e' x2 y2 gx gy vx u D Xnum dXnum Ynum
  dsimp only [e, e', x2, y2, gx, gy, vx, u, D, Xnum, dXnum, Ynum]
  simp only [tate26Dual3Model, tate26Model, weierstrassCubic, b2Of, b4Of, b6Of]
  exact ⟨by grind, by grind⟩

/-- **Theorem 4 (Universal Vélu `2`-Isogeny Curve Preservation & Differential Pullback `ϕ₂*ω = ω`):**
    Unifies EVERY `2`-isogeny arrow of `X₁(2,8) → X₁(2,4) → X₁(2,2)` (Wave 74)! -/
theorem velu2_preserves_curve_and_pullback (A B x y : Int) :
    let Xnum := x ^ 2 + A * x + B
    let dXnum := x ^ 2 - B
    let Ynum := y * (x ^ 2 - B)
    let e' := velu2AtZero A B
    -- 1. `ϕ₂*ω = ω` (cleared denominator `x²`): `2Y = (dX/dx)(2y)`
    2 * Ynum = dXnum * (2 * y) ∧
    -- 2. Exact morphism curve preservation over `ℤ[A, B, x]` (cleared denominator `x⁴`)!
    dXnum ^ 2 * (x ^ 3 + A * x ^ 2 + B * x) =
      x * (Xnum ^ 3 + e'.a2 * Xnum ^ 2 * x + e'.a4 * Xnum * x ^ 2) := by
  intro Xnum dXnum Ynum e'
  dsimp only [Xnum, dXnum, Ynum, e']
  simp only [velu2AtZero]
  exact ⟨by grind, by grind⟩

/-- **Theorem 5 (Exact Concrete Cremona Witness `30a2 → 30a6`, `ℤ/2×ℤ/6 → ℤ/2×ℤ/2`, 0 Axioms!):** -/
theorem wave81_30a2_to_30a6_witness :
    tateDisc (tate26Model 2) = 2 ^ 12 * 72900 ∧
    tateDisc (tate26Dual3Model 2) = 2 ^ 12 * 9000000 ∧
    (tate26Dual3Model 2).a4 = -5040 ∧
    (tate26Dual3Model 2).a6 = -112896 := by
  decide

#print axioms tate26_dual3_disc_and_splitting
#print axioms tate26_dual3_always_two_real_components
#print axioms velu26_3_preserves_curve_and_pullback
#print axioms velu2_preserves_curve_and_pullback
#print axioms wave81_30a2_to_30a6_witness

end BSDCertMazurNonCyclicThreeIsoWave81
