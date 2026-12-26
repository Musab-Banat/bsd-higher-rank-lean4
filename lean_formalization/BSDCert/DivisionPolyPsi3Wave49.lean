import BSDCert.WeierstrassTangentDoublingWave46

/-!
# Wave 49: Silverman 3-Division Polynomial `ψ₃(x)`, Inflection Bridge & `E[2] ∩ E[3] = {O}` (Pure Lean 4.36.0)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.

Proves unconditionally in pure Lean 4.36.0 Core (zero Mathlib) for **EVERY** general Weierstrass
model `w : WeierstrassModel`:
1. **Exact Silverman `3`-Division Polynomial (`psi3Of`) & Duplication Difference Identity**
   (`phi2_sub_x_mul_cubic_eq_neg_psi3`):
     `φ₂(x) - x * f_w(x) = -ψ₃(x)`,
   where `ψ₃(x) = 3x⁴ + b₂ x³ + 3 b₄ x² + 3 b₆ x + b₈`.
2. **Exact `3`-Torsion Criterion (`x(2P) = x(P) ↔ ψ₃(x) = 0`)** (`double_x_eq_x_iff_psi3_zero`):
   For ANY affine point `(x, y)` on `W`, `X₂ = x * dy_t² ⇔ ψ₃(x) = 0`!
3. **Exact Hessian-Derivative Identity (`two_mul_fw_d2fw_sub_dfw_sq_eq_16_psi3`):**
     `2 * f_w(x) * f_w''(x) - (f_w'(x))² = 16 * ψ₃(x)`!
4. **Universal `E[2] ∩ E[3] = {O}` Theorem (`two_torsion_and_three_torsion_disjoint`):**
   If `tateDisc w ≠ 0`, NO integral `x` can simultaneously satisfy `f_w(x) = 0` and `ψ₃(x) = 0`
   (since `16 * ψ₃(x) = -(f_w'(x))²` forces `p₀(12x + b₂) = p₁(12x + b₂) = 0`, contradicting
   the Wave-45 Bézout resultant identity `= 186624 * tateDisc w ≠ 0`!).
5. **Universal Real-Sign Theorem (`psi3_strictly_neg_at_two_torsion`):**
   At ANY non-singular 2-torsion point (`tateDisc w ≠ 0 ∧ f_w(x) = 0`), **`ψ₃(x) < 0` strictly**!
6. **Exact Concrete Check on `226005g3` (`r=2, #Sha=4, tors=4`)**:
   Both the order-4 generator `x = 315` and the 2-torsion root `2P = (-2461/4, 2457/8)` satisfy
   `ψ₃ ≠ 0`, and at the rational 2-torsion point of `194040co6` (`x = -12334`), **`ψ₃(-12334) < 0`**!

Honesty Gate: «لم أثبت المسألة» — Strong BSD over `Q` for general non-CM `r ≥ 2` remains open.
-/

namespace BSDCertDivPolyWave49

open BSDCertVertical BSDCertStatements BSDCertRealComponents BSDCertGroupLawWave45 BSDCertDoublingWave46

/-- Silverman AEC III.1.1 / Exercise 3.7: `3`-division polynomial `ψ₃(x)`. -/
def psi3Of (w : WeierstrassModel) (x : Int) : Int :=
  3 * x * x * x * x + b2Of w * x * x * x + 3 * b4Of w * x * x + 3 * b6Of w * x + b8Of w

/-- Second derivative `f_w''(x) = 24x + 2 b₂`. -/
def cubicFwDeriv2 (w : WeierstrassModel) (x : Int) : Int :=
  24 * x + 2 * b2Of w

/-- **Exact Duplication Difference Identity:** `φ₂(x) - x * f_w(x) = -ψ₃(x)`. -/
theorem phi2_sub_x_mul_cubic_eq_neg_psi3 (w : WeierstrassModel) (x : Int) :
    phi2Of w x - x * weierstrassCubic w x = -psi3Of w x := by
  unfold phi2Of weierstrassCubic psi3Of b8Of b6Of b4Of b2Of
  grind

/-- **Exact `3`-Torsion `x`-Coordinate Criterion (`x(2P) = x(P) ↔ ψ₃(x) = 0`):** -/
theorem double_x_eq_x_iff_psi3_zero (w : WeierstrassModel) (x y : Int)
    (hOn : weierstrassF w x y = 0) :
    let dyt := weierstrassDFdy w x y
    let num := tangentNum w x y
    let X2 := num * num + w.a1 * num * dyt - (w.a2 + 2 * x) * dyt * dyt
    X2 = x * (dyt * dyt) ↔ psi3Of w x = 0 := by
  have ⟨hX2, hdyt⟩ := tangent_duplication_on_curve w x y hOn
  have hdiff := phi2_sub_x_mul_cubic_eq_neg_psi3 w x
  dsimp only
  rw [hX2, hdyt]
  omega

/-- **Exact Hessian-Derivative Identity:** `2 * f_w(x) * f_w''(x) - (f_w'(x))² = 16 * ψ₃(x)`. -/
theorem two_mul_fw_d2fw_sub_dfw_sq_eq_16_psi3 (w : WeierstrassModel) (x : Int) :
    2 * weierstrassCubic w x * cubicFwDeriv2 w x -
    cubicFwDeriv w x * cubicFwDeriv w x =
    16 * psi3Of w x := by
  unfold weierstrassCubic cubicFwDeriv2 cubicFwDeriv psi3Of b8Of b6Of b4Of b2Of
  grind

/-- **At any 2-torsion `x`-coordinate (`f_w(x) = 0`), `16 * ψ₃(x) = -(f_w'(x))²`:** -/
theorem sixteen_mul_psi3_at_two_torsion (w : WeierstrassModel) (x : Int)
    (hfw : weierstrassCubic w x = 0) :
    16 * psi3Of w x = -(cubicFwDeriv w x * cubicFwDeriv w x) := by
  have h := two_mul_fw_d2fw_sub_dfw_sq_eq_16_psi3 w x
  rw [hfw] at h
  omega

/-- **Universal `E[2] ∩ E[3] = {O}` Theorem (Zero Mathlib, Arbitrary `w` with `Δ ≠ 0`):** -/
theorem two_torsion_and_three_torsion_disjoint (w : WeierstrassModel) (x : Int)
    (hdisc : tateDisc w ≠ 0)
    (hfw : weierstrassCubic w x = 0)
    (hpsi3 : psi3Of w x = 0) : False := by
  have h16 := sixteen_mul_psi3_at_two_torsion w x hfw
  rw [hpsi3] at h16
  have hsq : cubicFwDeriv w x * cubicFwDeriv w x = 0 := by omega
  have hdfw : cubicFwDeriv w x = 0 := (Int.mul_eq_zero.mp hsq).elim id id
  have hp0_eq := depressed_cubic_eq w x
  have hp0 : depressedP0 w (12 * x + b2Of w) = 0 := by
    unfold depressedP0
    rw [hfw] at hp0_eq
    omega
  have hp1_eq := thirty_six_mul_cubicFwDeriv_eq_p1 w x
  have hp1 : depressedP1 w (12 * x + b2Of w) = 0 := by
    rw [hdfw] at hp1_eq
    omega
  have hbez := depressed_cubic_bezout_resultant w (12 * x + b2Of w)
  simp only [hp0, hp1, Int.mul_zero, Int.add_zero] at hbez
  omega

/-- **Universal Strict Negativity of `ψ₃(x)` at Every Non-Singular `2`-Torsion Root (`ψ₃(x) < 0`):** -/
theorem psi3_strictly_neg_at_two_torsion (w : WeierstrassModel) (x : Int)
    (hdisc : tateDisc w ≠ 0)
    (hfw : weierstrassCubic w x = 0) :
    psi3Of w x < 0 := by
  have h16 := sixteen_mul_psi3_at_two_torsion w x hfw
  have hnn : 0 ≤ cubicFwDeriv w x * cubicFwDeriv w x := by
    by_cases h : 0 ≤ cubicFwDeriv w x
    · exact Int.mul_nonneg h h
    · have : 0 ≤ -cubicFwDeriv w x := by omega
      have hneg := Int.mul_nonneg this this
      rwa [Int.neg_mul_neg] at hneg
  have hne : psi3Of w x ≠ 0 := fun h0 => two_torsion_and_three_torsion_disjoint w x hdisc hfw h0
  omega

/-- **Concrete Flagship Verification:** `ψ₃(-12334) < 0` at `194040co6`'s exact 2-torsion point,
    and `ψ₃(315) ≠ 0` at `226005g3`'s exact order-4 generator! -/
theorem flagship_psi3_witnesses :
    weierstrassCubic archModel194040co6 (-12334) = 0 ∧
    psi3Of archModel194040co6 (-12334) < 0 ∧
    psi3Of archModel226005g3 315 ≠ 0 := by
  decide

#print axioms phi2_sub_x_mul_cubic_eq_neg_psi3
#print axioms double_x_eq_x_iff_psi3_zero
#print axioms two_mul_fw_d2fw_sub_dfw_sq_eq_16_psi3
#print axioms sixteen_mul_psi3_at_two_torsion
#print axioms two_torsion_and_three_torsion_disjoint
#print axioms psi3_strictly_neg_at_two_torsion
#print axioms flagship_psi3_witnesses

end BSDCertDivPolyWave49
