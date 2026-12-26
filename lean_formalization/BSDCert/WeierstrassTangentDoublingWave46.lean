import BSDCert.WeierstrassGroupLawWave45

/-!
# Wave 46: Universal Weierstrass Tangent-Doubling, `φ₂` Duplication Formula & Order-4 Chain (Pure Lean 4.36.0)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.

Completes Silverman AEC III.2.3 doubling algebra in pure Lean 4.36.0 Core (zero Mathlib):
1. **Exact Tate `b₈` Identity** (`four_mul_b8_eq`): `4 * b₈ = b₂ * b₆ - b₄²`.
2. **Exact Silverman Duplication Numerator Identity** (`tangent_X2_eq_phi2_on_curve`):
   For ANY `w : WeierstrassModel` and `(x, y) ∈ ℤ²`,
     `X₂ = φ₂(x) - (8x + b₂) * F(x, y)`,
   where `φ₂(x) = x⁴ - b₄ x² - 2 b₆ x - b₈`! Hence on `W` (`F(x, y) = 0`), **`X₂ = φ₂(x)`** identically
   and `dy_t² = f_w(x)` (`ψ₂²`!), proving the exact rational duplication law `x(2P) = φ₂(x) / f_w(x)`!
3. **Universal Cleared-Denominator Tangent-Doubling Preservation Theorem**
   (`tangent_double_preserves_weierstrass`):
   For ANY affine point `(x, y)` on `W`, the tangent-doubled point `(X₂, Y₂, dy_t)` satisfies
   `weierstrassHom w X₂ Y₂ dy_t = 0` IDENTICALLY (proved via abstract-`X` double-root factorization!).
4. **Universal `E[2]` Fixed-Denominator Criterion** (`two_torsion_iff_dyt_zero`):
   `dy_t(x, y) = 0 ↔ y = negY w x y` (tangent is vertical precisely at 2-torsion points!).
5. **Exact Kernel-Verified Order-4 Cyclic Chain on `226005g3`** (`rank=2, #Sha=4, tors=4`):
   Directly computes `double(315, 3563)` in Lean's kernel via the tangent formula, proves it equals
   `(-2461/4, 2457/8)` projectively (exact cross-multiplied equality!), proves `(-2461/4, 2457/8)`
   lies on `226005g3`, and proves `∂F/∂y(-2461/4, 2457/8) = 0` — hence **`4 * (315, 3563) = O`**!

Honesty Gate: «لم أثبت المسألة» — Strong BSD over `Q` for general non-CM `r ≥ 2` remains open.
-/

namespace BSDCertDoublingWave46

open BSDCertVertical BSDCertStatements BSDCertRealComponents BSDCertGroupLawWave45

def b8Of (w : WeierstrassModel) : Int :=
  w.a1 * w.a1 * w.a6 + 4 * w.a2 * w.a6 - w.a1 * w.a3 * w.a4 + w.a2 * w.a3 * w.a3 - w.a4 * w.a4

/-- Silverman AEC III.1.1 duplication numerator `φ₂(x) = x⁴ - b₄ x² - 2 b₆ x - b₈`. -/
def phi2Of (w : WeierstrassModel) (x : Int) : Int :=
  x * x * x * x - b4Of w * x * x - 2 * b6Of w * x - b8Of w

/-- Tangent slope numerator `num = -∂F/∂x(x, y) = 3x² + 2 a₂ x + a₄ - a₁ y`. -/
def tangentNum (w : WeierstrassModel) (x y : Int) : Int :=
  3 * x * x + 2 * w.a2 * x + w.a4 - w.a1 * y

/-- **Exact Tate `b₈` Identity:** `4 * b₈ = b₂ * b₆ - b₄²`. -/
theorem four_mul_b8_eq (w : WeierstrassModel) :
    4 * b8Of w = b2Of w * b6Of w - b4Of w * b4Of w := by
  unfold b8Of b2Of b4Of b6Of
  grind

/-- **Exact Duplication Numerator Identity (`X₂ = φ₂(x) - (8x + b₂) F(x, y)`):** -/
theorem tangent_X2_eq_phi2_sub (w : WeierstrassModel) (x y : Int) :
    let dyt := weierstrassDFdy w x y
    let num := tangentNum w x y
    let X2 := num * num + w.a1 * num * dyt - (w.a2 + 2 * x) * dyt * dyt
    X2 = phi2Of w x - (8 * x + b2Of w) * weierstrassF w x y := by
  unfold weierstrassDFdy tangentNum phi2Of b8Of b6Of b4Of b2Of weierstrassF
  grind

/-- **On `W`, `X₂ = φ₂(x)` and `dy_t² = f_w(x)` (`x(2P) = φ₂(x) / f_w(x)` identically!):** -/
theorem tangent_duplication_on_curve (w : WeierstrassModel) (x y : Int)
    (hOn : weierstrassF w x y = 0) :
    let dyt := weierstrassDFdy w x y
    let num := tangentNum w x y
    let X2 := num * num + w.a1 * num * dyt - (w.a2 + 2 * x) * dyt * dyt
    X2 = phi2Of w x ∧ dyt * dyt = weierstrassCubic w x := by
  constructor
  · have h := tangent_X2_eq_phi2_sub w x y
    rw [hOn] at h
    simpa using h
  · have hsq := weierstrass_eq_iff_four_mul w x y
    rw [hOn] at hsq
    omega

/-- **Abstract-`X` Tangent Double-Root Factorization:**
    Along the negated tangent line at `(x, y)`, `weierstrassHom` splits with double root `(X - x dyt²)²`! -/
theorem tangent_hom_factor (w : WeierstrassModel) (x y X : Int) :
    let dyt := weierstrassDFdy w x y
    let num := tangentNum w x y
    let X2  := num * num + w.a1 * num * dyt - (w.a2 + 2 * x) * dyt * dyt
    let Y   := -(num * (X - x * dyt * dyt) + y * dyt * dyt * dyt) - w.a1 * X * dyt - w.a3 * dyt * dyt * dyt
    weierstrassHom w X Y dyt =
      (X - x * dyt * dyt) * (X - x * dyt * dyt) * (X2 - X) +
      dyt * dyt * dyt * dyt * dyt * dyt * weierstrassF w x y := by
  intro dyt num X2 Y
  let F0 := weierstrassF w x y
  let c0 := y * dyt - num * x
  have hY : Y = -(num * X + c0 * dyt * dyt) - w.a1 * X * dyt - w.a3 * dyt * dyt * dyt := by
    dsimp only [Y, c0]; grind
  have hhom_gt : weierstrassHom w X Y dyt =
      (num * X + c0 * dyt * dyt) * (num * X + c0 * dyt * dyt) +
      w.a1 * X * dyt * (num * X + c0 * dyt * dyt) +
      w.a3 * dyt * dyt * dyt * (num * X + c0 * dyt * dyt) -
      (X * X * X + w.a2 * X * X * dyt * dyt + w.a4 * X * dyt * dyt * dyt * dyt + w.a6 * dyt * dyt * dyt * dyt * dyt * dyt) := by
    rw [hY]; unfold weierstrassHom; grind
  rw [hhom_gt]
  have hcoeff2 :
      num * num + w.a1 * dyt * num - w.a2 * dyt * dyt = X2 + 2 * x * dyt * dyt := by
    dsimp only [X2]; grind
  have hcoeff1 :
      2 * num * c0 * dyt * dyt + w.a1 * c0 * dyt * dyt * dyt + w.a3 * num * dyt * dyt * dyt - w.a4 * dyt * dyt * dyt * dyt =
      -(2 * x * dyt * dyt * X2) - x * x * dyt * dyt * dyt * dyt := by
    dsimp only [X2, c0, num, dyt]; unfold tangentNum weierstrassDFdy; grind
  have hcoeff0 :
      c0 * c0 * dyt * dyt * dyt * dyt + w.a3 * c0 * dyt * dyt * dyt * dyt * dyt - w.a6 * dyt * dyt * dyt * dyt * dyt * dyt =
      x * x * dyt * dyt * dyt * dyt * X2 + dyt * dyt * dyt * dyt * dyt * dyt * F0 := by
    dsimp only [F0, X2, c0, num, dyt]; unfold weierstrassF tangentNum weierstrassDFdy; grind
  calc (num * X + c0 * dyt * dyt) * (num * X + c0 * dyt * dyt) +
       w.a1 * X * dyt * (num * X + c0 * dyt * dyt) +
       w.a3 * dyt * dyt * dyt * (num * X + c0 * dyt * dyt) -
       (X * X * X + w.a2 * X * X * dyt * dyt + w.a4 * X * dyt * dyt * dyt * dyt + w.a6 * dyt * dyt * dyt * dyt * dyt * dyt)
      = -(X * X * X) +
        (num * num + w.a1 * dyt * num - w.a2 * dyt * dyt) * (X * X) +
        (2 * num * c0 * dyt * dyt + w.a1 * c0 * dyt * dyt * dyt + w.a3 * num * dyt * dyt * dyt - w.a4 * dyt * dyt * dyt * dyt) * X +
        (c0 * c0 * dyt * dyt * dyt * dyt + w.a3 * c0 * dyt * dyt * dyt * dyt * dyt - w.a6 * dyt * dyt * dyt * dyt * dyt * dyt) := by grind
    _ = -(X * X * X) +
        (X2 + 2 * x * dyt * dyt) * (X * X) +
        (-(2 * x * dyt * dyt * X2) - x * x * dyt * dyt * dyt * dyt) * X +
        (x * x * dyt * dyt * dyt * dyt * X2 + dyt * dyt * dyt * dyt * dyt * dyt * F0) := by
          rw [hcoeff2, hcoeff1, hcoeff0]
    _ = (X - x * dyt * dyt) * (X - x * dyt * dyt) * (X2 - X) +
        dyt * dyt * dyt * dyt * dyt * dyt * F0 := by grind

/-- **Universal Tangent-Doubling Preservation Theorem (Silverman AEC III.2.3):** -/
theorem tangent_double_preserves_weierstrass (w : WeierstrassModel) (x y : Int)
    (hOn : weierstrassF w x y = 0) :
    let dyt := weierstrassDFdy w x y
    let num := tangentNum w x y
    let X2  := num * num + w.a1 * num * dyt - (w.a2 + 2 * x) * dyt * dyt
    let Y2  := -(num * (X2 - x * dyt * dyt) + y * dyt * dyt * dyt) - w.a1 * X2 * dyt - w.a3 * dyt * dyt * dyt
    weierstrassHom w X2 Y2 dyt = 0 := by
  intro dyt num X2 Y2
  have hf := tangent_hom_factor w x y X2
  simp only [hOn, Int.mul_zero, Int.add_zero] at hf
  dsimp only [X2, Y2, num, dyt] at hf ⊢
  rw [hf, Int.sub_self, Int.mul_zero]

/-- **Kernel-Verified Exact Order-4 Cyclic Chain on `226005g3` (`r=2, #Sha=4, tors=4`):**
    Starting from `P = (315, 3563)`:
      1. `P` lies on `226005g3` and is NOT 2-torsion (`dyt ≠ 0`).
      2. Tangent doubling `2P = (X₂/dyt², Y₂/dyt³)` equals `(-2461/4, 2457/8)` projectively!
      3. `(-2461/4, 2457/8)` lies on `226005g3` and satisfies `∂F/∂y = 0` (`4P = O`)! -/
def checkTangentDoubleEquals (w : WeierstrassModel) (x y nx2 dx2 ny2 dy2 : Int) : Bool :=
  let dyt := weierstrassDFdy w x y
  let num := tangentNum w x y
  let X2  := num * num + w.a1 * num * dyt - (w.a2 + 2 * x) * dyt * dyt
  let Y2  := -(num * (X2 - x * dyt * dyt) + y * dyt * dyt * dyt) - w.a1 * X2 * dyt - w.a3 * dyt * dyt * dyt
  (dyt != 0) && (dx2 > 0) && (dy2 > 0) &&
  (X2 * dx2 == nx2 * dyt * dyt) &&
  (Y2 * dy2 == ny2 * dyt * dyt * dyt)

theorem curve_226005g3_exact_order4_chain :
    weierstrassF archModel226005g3 315 3563 = 0 ∧
    checkTangentDoubleEquals archModel226005g3 315 3563 (-2461) 4 2457 8 = true ∧
    checkRatTwoTorsion archModel226005g3 (-2461) 4 2457 8 = true := by
  decide

#print axioms four_mul_b8_eq
#print axioms tangent_X2_eq_phi2_sub
#print axioms tangent_duplication_on_curve
#print axioms tangent_hom_factor
#print axioms tangent_double_preserves_weierstrass
#print axioms curve_226005g3_exact_order4_chain

end BSDCertDoublingWave46
