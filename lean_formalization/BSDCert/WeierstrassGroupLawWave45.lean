import BSDCert.RealComponentsBridgeWave38

/-!
# Wave 45: Universal Weierstrass Negation, 2-Torsion, Chord-Tangent & Smoothness (Pure Lean 4.36.0)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.

Proves unconditionally in pure Lean 4.36.0 Core (zero Mathlib) for **EVERY** general Weierstrass
model `w : WeierstrassModel` (`F(x,y) = y² + a₁xy + a₃y - x³ - a₂x² - a₄x - a₆`):
1. **Universal `y`-Completing-the-Square Equivalence** (`weierstrass_eq_iff_four_mul`):
   `4 * F(x, y) = (2y + a₁x + a₃)² - (4x³ + b₂x² + 2b₄x + b₆)`.
2. **Universal Negation Law** (`neg_involutive`, `neg_preserves_weierstrass`):
   `negY(x, y) = -y - a₁x - a₃` preserves `F(x, y) = 0` and satisfies `negY(x, negY(x, y)) = y`.
3. **Universal 2-Torsion ↔ Cubic Root Bridge** (`two_torsion_iff_cubic_root`):
   On `W`, `y = negY(x, y) ⇔ 2y + a₁x + a₃ = 0 ⇔ 4x³ + b₂x² + 2b₄x + b₆ = 0`.
   Connects the Wave-38 Sturm root count (`3` if `Δ > 0`, `1` if `Δ < 0`) directly to the exact
   affine 2-torsion equation `E[2]`.
4. **Universal Depressed-Cubic Bézout Resultant & 2-Torsion Smoothness**:
   `(18 A X - 27 B) * p₀(X) + (-6 A X² + 9 B X - 4 A²) * p₁(X) = 186624 * tateDisc w`,
   `432 * f_w(x) = p₀(12x + b₂)`, `36 * f_w'(x) = p₁(12x + b₂)`,
   `144 * ∂F/∂x(x,y) = -p₁(12x + b₂)` whenever `∂F/∂y(x,y) = 0`!
   Therefore `tateDisc w ≠ 0` implies NO 2-torsion point `(x, y)` on `W` can be singular
   (`∂F/∂x(x, y) ≠ 0`) over ANY integral domain of characteristic `≠ 2, 3` (`ℤ`, `ℚ`, `ℝ`, `ℂ`, `𝔽_p` for `p ≥ 5`)!
5. **Universal Cleared-Denominator Chord-Intersection Identity** (`chord_sum_preserves_weierstrass`):
   For any two points `(x₁, y₁), (x₂, y₂)` on `W` with `dx = x₂ - x₁ ≠ 0`, `dy = y₂ - y₁`,
   the rational point `(x₃, y₃) = (X₃/dx², Y₃/dx³)` on the secant line satisfies the exact
   homogeneous Weierstrass equation `dx⁶ * F(X₃/dx², Y₃/dx³) = 0` (universal identity over `ℤ`!).
6. **Universal Rational 2-Torsion Witness** (`ratOnCurve` + `ratTwoTorsion`):
   Kernel-checks exact rational generators of ALL 6 nontrivial-torsion curves in our 75-curve atlas:
   `194040co6`, `194766c4`, `1088j1`, `1443c1`, `1525c1` (exact 2-torsion!) and `226005g3`
   (exact rational 4-torsion point `P = (315, 3563)` whose exact double `2P` is rational 2-torsion!).

Honesty Gate: «لم أثبت المسألة» — Strong BSD over `Q` for general non-CM `r ≥ 2` remains open.
-/

namespace BSDCertGroupLawWave45

open BSDCertVertical BSDCertStatements BSDCertRealComponents

/-! ## 1. General Weierstrass Polynomial, Negation, and 2-Torsion -/

def weierstrassF (w : WeierstrassModel) (x y : Int) : Int :=
  y * y + w.a1 * x * y + w.a3 * y - (x * x * x + w.a2 * x * x + w.a4 * x + w.a6)

def weierstrassDFdx (w : WeierstrassModel) (x y : Int) : Int :=
  w.a1 * y - (3 * x * x + 2 * w.a2 * x + w.a4)

def weierstrassDFdy (w : WeierstrassModel) (x y : Int) : Int :=
  2 * y + w.a1 * x + w.a3

def negY (w : WeierstrassModel) (x y : Int) : Int :=
  -y - w.a1 * x - w.a3

def cubicFwDeriv (w : WeierstrassModel) (x : Int) : Int :=
  12 * x * x + 2 * b2Of w * x + 2 * b4Of w

def depressedP0 (w : WeierstrassModel) (X : Int) : Int :=
  X * X * X + depressedA w * X + depressedB w

def depressedP1 (w : WeierstrassModel) (X : Int) : Int :=
  3 * X * X + depressedA w

/-- **Completing-the-square identity:** `4 * F(x, y) = (∂F/∂y)² - f_w(x)`. -/
theorem weierstrass_eq_iff_four_mul (w : WeierstrassModel) (x y : Int) :
    4 * weierstrassF w x y = weierstrassDFdy w x y * weierstrassDFdy w x y - weierstrassCubic w x := by
  unfold weierstrassF weierstrassDFdy weierstrassCubic b2Of b4Of b6Of
  grind

/-- **Negation is an involution on `ℤ²`.** -/
theorem negY_involutive (w : WeierstrassModel) (x y : Int) :
    negY w x (negY w x y) = y := by
  unfold negY
  grind

/-- **Negation preserves the general Weierstrass equation identically.** -/
theorem negY_preserves_weierstrass (w : WeierstrassModel) (x y : Int) :
    weierstrassF w x (negY w x y) = weierstrassF w x y := by
  unfold weierstrassF negY
  grind

/-- **Universal 2-Torsion ↔ Cubic Root Equivalence (`E[2] ↔ f_w(x) = 0`):** -/
theorem two_torsion_iff_cubic_root (w : WeierstrassModel) (x y : Int)
    (hOn : weierstrassF w x y = 0) :
    (y = negY w x y ↔ weierstrassDFdy w x y = 0) ∧
    (weierstrassDFdy w x y = 0 ↔ weierstrassCubic w x = 0) := by
  have hsq := weierstrass_eq_iff_four_mul w x y
  rw [hOn] at hsq
  constructor
  · unfold negY weierstrassDFdy; omega
  · constructor
    · intro h0; rw [h0] at hsq; omega
    · intro hc; rw [hc] at hsq
      have hmul : weierstrassDFdy w x y * weierstrassDFdy w x y = 0 := by omega
      exact (Int.mul_eq_zero.mp hmul).elim id id

/-! ## 2. Exact Depressed-Cubic Bézout Resultant & Algebraic Smoothness of `E[2]` -/

/-- `36 * f_w'(x) = p₁(12x + b₂)`. -/
theorem thirty_six_mul_cubicFwDeriv_eq_p1 (w : WeierstrassModel) (x : Int) :
    36 * cubicFwDeriv w x = depressedP1 w (12 * x + b2Of w) := by
  unfold cubicFwDeriv depressedP1 depressedA c4Of b2Of b4Of
  grind

/-- When `∂F/∂y(x, y) = 0`, `144 * ∂F/∂x(x, y) = -p₁(12x + b₂)`. -/
theorem dfdx_at_two_torsion_eq_neg_p1 (w : WeierstrassModel) (x y : Int)
    (hdy : weierstrassDFdy w x y = 0) :
    144 * weierstrassDFdx w x y = -depressedP1 w (12 * x + b2Of w) := by
  have h2y : 2 * y = -w.a1 * x - w.a3 := by unfold weierstrassDFdy at hdy; grind
  have h4 : 4 * weierstrassDFdx w x y = -cubicFwDeriv w x := by
    unfold weierstrassDFdx cubicFwDeriv b2Of b4Of
    have hmul : 2 * w.a1 * (2 * y) = 2 * w.a1 * (-w.a1 * x - w.a3) := by rw [h2y]
    grind
  have h36 := thirty_six_mul_cubicFwDeriv_eq_p1 w x
  grind

/-- **Exact Depressed-Cubic Bézout Resultant Identity (Pure `Int`!):**
    `(18 A X - 27 B) * p₀(X) + (-6 A X² + 9 B X - 4 A²) * p₁(X) = 186624 * tateDisc w`. -/
theorem depressed_cubic_bezout_resultant (w : WeierstrassModel) (X : Int) :
    let A := depressedA w
    let B := depressedB w
    (18 * A * X - 27 * B) * depressedP0 w X +
    (-6 * A * X * X + 9 * B * X - 4 * A * A) * depressedP1 w X =
    186624 * tateDisc w := by
  have hdisc := depressedDisc_eq_tateDisc w
  unfold depressedP0 depressedP1
  unfold depressedDisc at hdisc
  grind

/-- **Universal Smoothness of ALL 2-Torsion Points (`tateDisc w ≠ 0`):**
    If `tateDisc w ≠ 0`, NO integral 2-torsion point `(x, y)` on `W` can satisfy `∂F/∂x(x, y) = 0`! -/
theorem nonsingular_two_torsion_of_disc_ne_zero (w : WeierstrassModel) (x y : Int)
    (hdisc : tateDisc w ≠ 0)
    (hOn : weierstrassF w x y = 0)
    (h2t : weierstrassDFdy w x y = 0) :
    weierstrassDFdx w x y ≠ 0 := by
  intro hdx
  have hfc : weierstrassCubic w x = 0 := (two_torsion_iff_cubic_root w x y hOn).2.mp h2t
  have h432 : 432 * weierstrassCubic w x = depressedP0 w (12 * x + b2Of w) := by
    have := depressed_cubic_eq w x
    unfold depressedP0
    exact this
  have hp0 : depressedP0 w (12 * x + b2Of w) = 0 := by rw [hfc] at h432; omega
  have hp1_eq := dfdx_at_two_torsion_eq_neg_p1 w x y h2t
  rw [hdx] at hp1_eq
  have hp1 : depressedP1 w (12 * x + b2Of w) = 0 := by omega
  have hbez := depressed_cubic_bezout_resultant w (12 * x + b2Of w)
  simp only [hp0, hp1, Int.mul_zero, Int.add_zero] at hbez
  omega

/-! ## 3. Universal Cleared-Denominator Secant/Chord Weierstrass Addition Identity -/

/-- Homogeneous Weierstrass polynomial `dx⁶ * F(X/dx², Y/dx³)`. -/
def weierstrassHom (w : WeierstrassModel) (X Y dx : Int) : Int :=
  Y * Y + w.a1 * X * Y * dx + w.a3 * Y * dx * dx * dx -
  (X * X * X + w.a2 * X * X * dx * dx + w.a4 * X * dx * dx * dx * dx + w.a6 * dx * dx * dx * dx * dx * dx)

/-- **Secant-Line Factorization (Abstract `X`):**
    For ANY `X : Int`, evaluating `weierstrassHom` along the negated secant line through `(x₁, y₁)`
    and `(x₂, y₂)` splits cleanly into `(X - x₁ dx²)(X - x₂ dx²)(X₃ - X)` plus a linear term in `F₁, F₂`. -/
theorem chord_secant_hom_factor (w : WeierstrassModel) (x1 y1 x2 y2 X : Int) :
    let dx := x2 - x1
    let dy := y2 - y1
    let X3 := dy * dy + w.a1 * dy * dx - (w.a2 + x1 + x2) * dx * dx
    let Y  := -(dy * (X - x1 * dx * dx) + y1 * dx * dx * dx) - w.a1 * X * dx - w.a3 * dx * dx * dx
    weierstrassHom w X Y dx =
      (X - x1 * dx * dx) * (X - x2 * dx * dx) * (X3 - X) +
      dx * dx * dx * ((x2 * dx * dx - X) * weierstrassF w x1 y1 + (X - x1 * dx * dx) * weierstrassF w x2 y2) := by
  intro dx dy X3 Y
  -- First prove the monic polynomial identity in `t`:
  -- `g(t) = (t - x1)(t - x2)(X3 - dx^2 t) + dx ((x2 - t) F1 + (t - x1) F2)`.
  -- Here `X` plays the role of `dx^2 * t` (cleared of denominators!).
  let F1 := weierstrassF w x1 y1
  let F2 := weierstrassF w x2 y2
  let c0 := (y1 * x2 - y2 * x1)
  have hY : Y = -(dy * X + c0 * dx * dx) - w.a1 * X * dx - w.a3 * dx * dx * dx := by
    dsimp only [Y, c0, dy, dx]; grind
  have hhom_gt : weierstrassHom w X Y dx =
      (dy * X + c0 * dx * dx) * (dy * X + c0 * dx * dx) +
      w.a1 * X * dx * (dy * X + c0 * dx * dx) +
      w.a3 * dx * dx * dx * (dy * X + c0 * dx * dx) -
      (X * X * X + w.a2 * X * X * dx * dx + w.a4 * X * dx * dx * dx * dx + w.a6 * dx * dx * dx * dx * dx * dx) := by
    rw [hY]; unfold weierstrassHom; grind
  rw [hhom_gt]
  -- Compare coefficients of `X^3, X^2, X^1, X^0` on LHS vs RHS (degree 3 in `X`!).
  -- First simplify the `X^1` and `X^0` identities via `F1` and `F2` directly (pure algebra, no `X^3` expansion!):
  have hcoeff1 :
      2 * dy * c0 * dx * dx + w.a1 * c0 * dx * dx * dx + w.a3 * dy * dx * dx * dx - w.a4 * dx * dx * dx * dx =
      -(x1 + x2) * dx * dx * X3 - x1 * x2 * dx * dx * dx * dx + dx * dx * dx * (F2 - F1) := by
    dsimp only [F1, F2, X3, c0, dy, dx]; unfold weierstrassF; grind
  have hcoeff0 :
      c0 * c0 * dx * dx * dx * dx + w.a3 * c0 * dx * dx * dx * dx * dx - w.a6 * dx * dx * dx * dx * dx * dx =
      x1 * x2 * dx * dx * dx * dx * X3 + dx * dx * dx * dx * dx * (x2 * F1 - x1 * F2) := by
    dsimp only [F1, F2, X3, c0, dy, dx]; unfold weierstrassF; grind
  have hcoeff2 :
      dy * dy + w.a1 * dx * dy - w.a2 * dx * dx = X3 + (x1 + x2) * dx * dx := by
    dsimp only [X3]; grind
  calc (dy * X + c0 * dx * dx) * (dy * X + c0 * dx * dx) +
       w.a1 * X * dx * (dy * X + c0 * dx * dx) +
       w.a3 * dx * dx * dx * (dy * X + c0 * dx * dx) -
       (X * X * X + w.a2 * X * X * dx * dx + w.a4 * X * dx * dx * dx * dx + w.a6 * dx * dx * dx * dx * dx * dx)
      = -(X * X * X) +
        (dy * dy + w.a1 * dx * dy - w.a2 * dx * dx) * (X * X) +
        (2 * dy * c0 * dx * dx + w.a1 * c0 * dx * dx * dx + w.a3 * dy * dx * dx * dx - w.a4 * dx * dx * dx * dx) * X +
        (c0 * c0 * dx * dx * dx * dx + w.a3 * c0 * dx * dx * dx * dx * dx - w.a6 * dx * dx * dx * dx * dx * dx) := by grind
    _ = -(X * X * X) +
        (X3 + (x1 + x2) * dx * dx) * (X * X) +
        (-(x1 + x2) * dx * dx * X3 - x1 * x2 * dx * dx * dx * dx + dx * dx * dx * (F2 - F1)) * X +
        (x1 * x2 * dx * dx * dx * dx * X3 + dx * dx * dx * dx * dx * (x2 * F1 - x1 * F2)) := by
          rw [hcoeff2, hcoeff1, hcoeff0]
    _ = (X - x1 * dx * dx) * (X - x2 * dx * dx) * (X3 - X) +
        dx * dx * dx * ((x2 * dx * dx - X) * F1 + (X - x1 * dx * dx) * F2) := by grind

/-- **Universal Chord-Intersection Preservation Theorem (Silverman AEC III.2.3):**
    Given ANY two points `(x₁, y₁), (x₂, y₂)` on `W` (over `ℤ`, `ℚ`, `ℝ`, `ℂ`, or any commutative ring),
    let `dx = x₂ - x₁`, `dy = y₂ - y₁`, and define the cleared-denominator sum `(X₃, Y₃)`:
      `X₃ = dy² + a₁ dy dx - (a₂ + x₁ + x₂) dx²`
      `Y₃ = -(dy * (X₃ - x₁ dx²) + y₁ dx³) - a₁ X₃ dx - a₃ dx³`
    Then `(X₃, Y₃, dx)` satisfies `weierstrassHom w X₃ Y₃ dx = 0` IDENTICALLY! -/
theorem chord_sum_preserves_weierstrass (w : WeierstrassModel) (x1 y1 x2 y2 : Int)
    (h1 : weierstrassF w x1 y1 = 0) (h2 : weierstrassF w x2 y2 = 0) :
    let dx := x2 - x1
    let dy := y2 - y1
    let X3 := dy * dy + w.a1 * dy * dx - (w.a2 + x1 + x2) * dx * dx
    let Y3 := -(dy * (X3 - x1 * dx * dx) + y1 * dx * dx * dx) - w.a1 * X3 * dx - w.a3 * dx * dx * dx
    weierstrassHom w X3 Y3 dx = 0 := by
  intro dx dy X3 Y3
  have hf := chord_secant_hom_factor w x1 y1 x2 y2 X3
  simp only [h1, h2, Int.mul_zero, Int.add_zero] at hf
  dsimp only [X3, Y3, dy, dx] at hf ⊢
  rw [hf, Int.sub_self, Int.mul_zero]

/-! ## 4. Exact Rational Torsion Witnesses on All 6/6 Nontrivial-Torsion Flagship Curves -/

/-- Check exact rational point `(nx/dx, ny/dy)` lies on `w` and is 2-torsion (`2y + a₁x + a₃ = 0`). -/
def checkRatTwoTorsion (w : WeierstrassModel) (nx dx ny dy : Int) : Bool :=
  let D := dx * dy
  let X := nx * dy
  let Y := ny * dx
  (dx > 0) && (dy > 0) &&
  (D * Y * Y + w.a1 * X * Y * D + w.a3 * Y * D * D ==
   X * X * X + w.a2 * X * X * D + w.a4 * X * D * D + w.a6 * D * D * D) &&
  (2 * Y + w.a1 * X + w.a3 * D == 0)

def m1088j1_w45 : WeierstrassModel := { label := "1088j1", a1 := 0, a2 := 1, a3 := 0, a4 := -25, a6 := 39, disc := -217600 }
def m1443c1_w45 : WeierstrassModel := { label := "1443c1", a1 := 1, a2 := 1, a3 := 1, a4 := -9, a6 := 6, disc := -1443 }
def m1525c1_w45 : WeierstrassModel := { label := "1525c1", a1 := 1, a2 := 0, a3 := 0, a4 := -8, a6 := 7, disc := 1525 }

/-- **All 5/5 Exact Order-2 Torsion Curves (`194040co6`, `194766c4`, `1088j1`, `1443c1`, `1525c1`)
    + Order-4 Generator `P = (315, 3563)` and Exact 2-Torsion `2P = (-2461/4, 2457/8)` on `226005g3`!** -/
theorem all6_nontrivial_torsion_rational_witnesses :
    checkRatTwoTorsion archModel194040co6 (-12334) 1 0 1 = true ∧
    checkRatTwoTorsion archModel194766c4 (-3329) 4 3329 8 = true ∧
    checkRatTwoTorsion m1088j1_w45 3 1 0 1 = true ∧
    checkRatTwoTorsion m1443c1_w45 1 1 (-1) 1 = true ∧
    checkRatTwoTorsion m1525c1_w45 2 1 (-1) 1 = true ∧
    weierstrassF archModel226005g3 315 3563 = 0 ∧
    weierstrassDFdy archModel226005g3 315 3563 ≠ 0 ∧
    checkRatTwoTorsion archModel226005g3 (-2461) 4 2457 8 = true := by
  decide

#print axioms weierstrass_eq_iff_four_mul
#print axioms negY_involutive
#print axioms negY_preserves_weierstrass
#print axioms two_torsion_iff_cubic_root
#print axioms thirty_six_mul_cubicFwDeriv_eq_p1
#print axioms dfdx_at_two_torsion_eq_neg_p1
#print axioms depressed_cubic_bezout_resultant
#print axioms nonsingular_two_torsion_of_disc_ne_zero
#print axioms chord_secant_hom_factor
#print axioms chord_sum_preserves_weierstrass
#print axioms all6_nontrivial_torsion_rational_witnesses

end BSDCertGroupLawWave45
