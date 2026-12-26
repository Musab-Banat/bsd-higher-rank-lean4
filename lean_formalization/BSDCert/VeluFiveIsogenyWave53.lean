import BSDCert.VeluThreeIsogenyWave52

/-!
# Wave 53: Universal Vélu `5`-Isogeny on `X₁(5)` Tate Normal Form & Exponent-Swap Duality `(5,1) ↔ (1,5)` (Pure Lean 4.36.0)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.

Completes our universal pure-Core Vélu isogeny tower for the three smallest prime genus-0 modular curves
**`X₀(2)` (Wave 48), `X₀(3)` (Wave 52), and `X₀(5)` (Wave 53)**!
1. **Universal `X₁(5)` Tate Normal Form (`tate5Model b`):**
   `E_b : y² + (1-b) xy - b y = x³ - b x²`, with exact discriminant `Δ(E_b) = b⁵ (b² - 11b - 1)`
   (`tate5_disc_eq`) and smooth rational `5`-torsion cyclic subgroup `{O, (0,0), (b,b²), (b,0), (0,b)}`
   (`velu5_kernel_on_curve`).
2. **Exact Exponent-Swap Discriminant Duality (`velu5_dual_disc_law`):**
   For the Vélu `5`-isogenous curve `E'_b : y² + (1-b) xy - b y = x³ - b x² + A₄ x + A₆`
   with `A₄ = -5 b³ - 10 b² + 5 b`, `A₆ = -b⁵ - 10 b⁴ + 5 b³ - 15 b² + b`:
     `Δ(E'_b) = b (b² - 11b - 1)⁵`  (swapping exponents `(5, 1) ↔ (1, 5)`!).
3. **Invariant Differential Pullback (`velu5_differential_pullback`):**
   Exact polynomial identity `(x(x-b))³ (2Y + a₁ X + a₃) = (2y + a₁ x + a₃) · N_{dX}(x)` over `ℤ[b, x, y]`.
4. **Universal Vélu `5`-Isogeny Curve Preservation (`velu5_isogeny_preserves_curve`):**
   Cleared-denominator exact factorization over `ℤ[b, x, y]` proving `ϕ₅(x, y) ∈ E'_b` for every
   affine `(x, y) ∈ E_b` with `x ≠ 0, b`!
5. **Exact Concrete `X₁(5)` Witnesses (`velu5_flagship_witnesses`, 0 axioms!):**
   - `11a3` (`b = 1`): `Δ = -11`, `Δ' = -11⁵ = -161051` (`11a1`'s famous `5`-isogenous partner!)
   - `11a1`-class (`b = -1`): `Δ = -11`, `Δ' = -161051`
   - `38b1` (`b = 2`): `Δ = -608`, `Δ' = -4952198`
   - `123a1` (`b = -3`, rank 1!): `Δ = -9963`, `Δ' = -347568603`
   - `175a1` (`b = -7`, rank 1!): `Δ = -2100875`, `Δ' = -213623046875`!

Honesty Gate: «لم أثبت المسألة» — Strong BSD over `Q` for general non-CM `r ≥ 2` remains open.
-/

namespace BSDCertVelu5Wave53

open BSDCertVertical BSDCertStatements BSDCertGroupLawWave45

/-- Universal `X₁(5)` Tate normal form `E_b : y² + (1-b) xy - b y = x³ - b x²`. -/
def tate5Model (b : Int) : WeierstrassModel :=
  { label := "tate5", a1 := 1 - b, a2 := -b, a3 := -b, a4 := 0, a6 := 0,
    disc := b * b * b * b * b * (b * b - 11 * b - 1) }

/-- Vélu `5`-isogenous codomain `E'_b`. -/
def tate5DualModel (b : Int) : WeierstrassModel :=
  let d := b * b - 11 * b - 1
  { label := "tate5_dual", a1 := 1 - b, a2 := -b, a3 := -b,
    a4 := -5 * b * b * b - 10 * b * b + 5 * b,
    a6 := -b * b * b * b * b - 10 * b * b * b * b + 5 * b * b * b - 15 * b * b + b,
    disc := b * d * d * d * d * d }

/-- Cleared-denominator `x`-coordinate numerator of `ϕ₅` (denominator `D² = (x(x-b))²`). -/
def phi5XNum (b x : Int) : Int :=
  x * x * x * x * x - 2 * b * x * x * x * x + (b * b * b + 3 * b * b - b) * x * x * x +
    (-3 * b * b * b + 3 * b * b) * x * x + (b * b * b * b - 3 * b * b * b) * x + b * b * b * b

/-- Numerator of `dX/dx` (denominator `D³ = (x(x-b))³`). -/
def phi5DXNum (b x : Int) : Int :=
  x * x * x * x * x * x - 3 * b * x * x * x * x * x +
    (-b * b * b + b * b + b) * x * x * x * x + (-b * b * b * b + 3 * b * b * b - 5 * b * b) * x * x * x +
    (-3 * b * b * b * b + 9 * b * b * b) * x * x + (b * b * b * b * b - 7 * b * b * b * b) * x +
    2 * b * b * b * b * b

/-- Cleared-denominator `y`-coordinate numerator of `ϕ₅` (denominator `D³ = (x(x-b))³`). -/
def phi5YNum (b x y : Int) : Int :=
  y * x * x * x * x * x * x +
    (-3 * b * y + (b * b * b * b + b * b * b - 3 * b * b + b)) * x * x * x * x * x +
    ((-b * b * b + b * b + b) * y + (-4 * b * b * b * b + 10 * b * b * b - 5 * b * b)) * x * x * x * x +
    ((-b * b * b * b + 3 * b * b * b - 5 * b * b) * y + (4 * b * b * b * b * b - 13 * b * b * b * b + 10 * b * b * b)) * x * x * x +
    ((-3 * b * b * b * b + 9 * b * b * b) * y + (-b * b * b * b * b * b + 8 * b * b * b * b * b - 10 * b * b * b * b)) * x * x +
    ((b * b * b * b * b - 7 * b * b * b * b) * y + (-2 * b * b * b * b * b * b + 5 * b * b * b * b * b)) * x +
    (2 * b * b * b * b * b * y - b * b * b * b * b * b)

/-- **Theorem 1:** Exact discriminant of `E_b` is `b⁵ (b² - 11b - 1)`. -/
theorem tate5_disc_eq (b : Int) :
    tateDisc (tate5Model b) = b * b * b * b * b * (b * b - 11 * b - 1) := by
  unfold tateDisc tate5Model
  dsimp only
  grind

/-- **Theorem 2 (Exponent-Swap Discriminant Duality `(5,1) ↔ (1,5)`):**
    `Δ(E'_b) = b (b² - 11b - 1)⁵`! -/
theorem velu5_dual_disc_law (b : Int) :
    let d := b * b - 11 * b - 1
    tateDisc (tate5DualModel b) = b * d * d * d * d * d := by
  intro d
  dsimp only [d]
  unfold tateDisc tate5DualModel
  dsimp only
  grind

/-- **Theorem 3 (All 4 Affine Points of `E_b[5]` Lie on `E_b` & Pair Under Negation):** -/
theorem velu5_kernel_on_curve (b : Int) :
    weierstrassF (tate5Model b) 0 0 = 0 ∧
    weierstrassF (tate5Model b) 0 b = 0 ∧
    weierstrassF (tate5Model b) b (b * b) = 0 ∧
    weierstrassF (tate5Model b) b 0 = 0 ∧
    negY (tate5Model b) 0 0 = b ∧
    negY (tate5Model b) b (b * b) = 0 := by
  unfold weierstrassF negY tate5Model
  dsimp only
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- **Theorem 4 (Invariant Differential Pullback `ϕ₅* ω_{E'_b} = ω_{E_b}`):** -/
theorem velu5_differential_pullback (b x y : Int) :
    let D := x * (x - b)
    2 * phi5YNum b x y + (1 - b) * D * phi5XNum b x - b * D * D * D =
      (2 * y + (1 - b) * x - b) * phi5DXNum b x := by
  intro D
  dsimp only [D]
  unfold phi5YNum phi5XNum phi5DXNum
  grind

/-- **Theorem 5 (Universal Vélu `5`-Isogeny Curve Preservation):**
    Every affine `(x, y)` on `E_b` maps (with denominators `D²`, `D³`, `D = x(x-b)`) onto `E'_b`! -/
theorem velu5_isogeny_preserves_curve (b x y : Int)
    (hpt : weierstrassF (tate5Model b) x y = 0) :
    let D := x * (x - b)
    let D2 := D * D
    let D3 := D2 * D
    let D4 := D2 * D2
    let D6 := D3 * D3
    let Xn := phi5XNum b x
    let Yn := phi5YNum b x y
    let A4 := -5 * b * b * b - 10 * b * b + 5 * b
    let A6 := -b * b * b * b * b - 10 * b * b * b * b + 5 * b * b * b - 15 * b * b + b
    Yn * Yn + (1 - b) * D * Xn * Yn - b * D3 * Yn -
      (Xn * Xn * Xn - b * D2 * Xn * Xn + A4 * D4 * Xn + A6 * D6) = 0 := by
  intro D D2 D3 D4 D6 Xn Yn A4 A6
  have hF : y * y + (1 - b) * x * y - b * y - (x * x * x - b * x * x) = 0 := by
    unfold weierstrassF tate5Model at hpt
    dsimp only at hpt
    grind
  -- Eliminate `y²` using `hF` after noting `4 * (F') = (2Y + a₁ X + a₃)² - f_{E'}(X)`!
  -- By Theorem 4 (`velu5_differential_pullback`), `2Y + a₁ X + a₃` factors cleanly via `2y + a₁ x + a₃`!
  have hdp := velu5_differential_pullback b x y
  dsimp only at hdp
  have hfac :
      4 * (Yn * Yn + (1 - b) * D * Xn * Yn - b * D3 * Yn -
        (Xn * Xn * Xn - b * D2 * Xn * Xn + A4 * D4 * Xn + A6 * D6)) =
      4 * (phi5DXNum b x * phi5DXNum b x) *
        (y * y + (1 - b) * x * y - b * y - (x * x * x - b * x * x)) := by
    -- Expand difference in terms of `(2Y+a1*X+a3)^2 - (2y+a1*x+a3)^2 * DX^2 = 0` via `hdp`:
    have hsq :
        (2 * Yn + (1 - b) * D * Xn - b * D3) * (2 * Yn + (1 - b) * D * Xn - b * D3) =
        ((2 * y + (1 - b) * x - b) * (2 * y + (1 - b) * x - b)) *
          (phi5DXNum b x * phi5DXNum b x) := by
      have : (2 * Yn + (1 - b) * D * Xn - b * D3) =
             (2 * y + (1 - b) * x - b) * phi5DXNum b x := by
        dsimp only [D, D3, Xn, Yn]
        grind
      rw [this]; grind
    -- Pure `x, b` polynomial identity: `4*RHS(E') + (a1*X+a3)^2 = (4*RHS(E) + (a1*x+a3)^2) * DX^2`!
    have hx :
        4 * (Xn * Xn * Xn - b * D2 * Xn * Xn + A4 * D4 * Xn + A6 * D6) +
          ((1 - b) * D * Xn - b * D3) * ((1 - b) * D * Xn - b * D3) =
        (4 * (x * x * x - b * x * x) + ((1 - b) * x - b) * ((1 - b) * x - b)) *
          (phi5DXNum b x * phi5DXNum b x) := by
      dsimp only [D, D2, D3, D4, D6, Xn, A4, A6, phi5XNum, phi5DXNum]
      grind
    grind
  rw [hF, Int.mul_zero] at hfac
  omega

/-- **Theorem 6 (Concrete `X₁(5)` Witnesses incl. `11a3`, `38b1`, `123a1`, 0 axioms!):** -/
theorem velu5_flagship_witnesses :
    tateDisc (tate5Model 1) = -11 ∧
    tateDisc (tate5DualModel 1) = -161051 ∧
    tateDisc (tate5Model (-1)) = -11 ∧
    tateDisc (tate5DualModel (-1)) = -161051 ∧
    tateDisc (tate5Model 2) = -608 ∧
    tateDisc (tate5DualModel 2) = -4952198 ∧
    tateDisc (tate5Model (-3)) = -9963 ∧
    tateDisc (tate5DualModel (-3)) = -347568603 ∧
    tateDisc (tate5Model (-7)) = -2100875 ∧
    tateDisc (tate5DualModel (-7)) = -213623046875 := by
  decide

#print axioms tate5_disc_eq
#print axioms velu5_dual_disc_law
#print axioms velu5_kernel_on_curve
#print axioms velu5_differential_pullback
#print axioms velu5_isogeny_preserves_curve
#print axioms velu5_flagship_witnesses

end BSDCertVelu5Wave53
