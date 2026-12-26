import BSDCert.SilvermanPsi4Wave50

/-!
# Wave 52: Universal Vélu `3`-Isogeny on Tate Normal Form, Exponent-Swap Discriminant Duality & `ϕ̂₃ ∘ ϕ₃ = [3]` (Pure Lean 4.36.0)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.

Formalizes the universal `3`-isogeny theory complementing Wave 48 (Vélu `2`-isogeny) and
Waves 45–50 (Silverman AEC III.1–III.4):
1. **Universal Tate `E[3]` Normal Form (`tate3Model a₁ a₃`):** `y² + a₁ xy + a₃ y = x³`
   with `tateDisc = a₃³ (a₁³ - 27 a₃)` (`tate3_disc_eq`), smooth order-3 origin `T = (0, 0)`
   with `-T = (0, -a₃)` and `ψ₃(0) = 0` (`velu3_origin_order3`).
2. **Exact Exponent-Swap Discriminant Duality (`velu3_dual_disc_law`):**
   For the Vélu `3`-isogenous curve `E' : y² + a₁ xy + a₃ y = x³ - 5 a₁ a₃ x - (a₁³ a₃ + 7 a₃²)`,
     `Δ(E') = a₃ (a₁³ - 27 a₃)³`  (swapping exponents `(3, 1) ↔ (1, 3)`!).
3. **Universal Curve Preservation (`velu3_isogeny_preserves_curve`):**
   The cleared-denominator Vélu map `ϕ₃(x, y) = (x'/x², y'/x³)` preserves the curve equation identically
   over `ℤ[a₁, a₃, x, y]`, and satisfies the invariant-differential pullback law
   `x³ (2Y + a₁ X + a₃) = (2y + a₁ x + a₃)(x³ - a₁ a₃ x - 2 a₃²)` (`velu3_differential_pullback`).
4. **Universal Dual `3`-Isogeny Kernel Factorization (`velu3_dual_psi3_factor`):**
   `81 ψ₃(E')(s/3) = 3 (s + a₁²) (s³ - 81 a₁ a₃ s - 27 a₁³ a₃ - 729 a₃²)`, pinning the dual kernel
   `x`-coordinate to `X₀ = -a₁² / 3`!
5. **Exact Degree-9 Composition Law `ϕ̂₃ ∘ ϕ₃ = [3]` (`velu3_dual_comp_eq_mult3`):**
   Chaining Waves 45, 49, and 50 (`f_w`, `ψ₃`, `ψ₄_num`), proves the cleared-denominator polynomial identity
     `3 · ϕ̂₃(ϕ₃(x)) - 2 a₁² = 27 · (x - f_w(x) ψ₄_num(x) / ψ₃(x)²)`
   identically over `ℤ[a₁, a₃, x]`!
6. **Concrete 0-Axiom Witnesses (`velu3_flagship_witnesses`):**
   - `19a3 = Tate(2, 1)` (`Δ = -19`, `Δ' = -6859`) and `37b1 = Tate(4, 1)` (`Δ = 37`, `Δ' = 50653`),
   - Rank-2 non-CM `3`-torsion curves **`4396c1 = Tate(4, 14)`** (`tam: 9 → 3`) and
     **`7733d1 = Tate(10, 11)`** (`tam: 3 → 9`)!

Honesty Gate: «لم أثبت المسألة» — Strong BSD over `Q` for general non-CM `r ≥ 2` remains open.
-/

namespace BSDCertVelu3Wave52

open BSDCertVertical BSDCertStatements BSDCertRealComponents BSDCertGroupLawWave45
open BSDCertDoublingWave46 BSDCertDivPolyWave49 BSDCertPsi4Wave50

/-- Universal Tate normal form `E_{a₁,a₃} : y² + a₁ xy + a₃ y = x³` with rational 3-torsion point `(0, 0)`. -/
def tate3Model (a1 a3 : Int) : WeierstrassModel :=
  { label := "tate3", a1 := a1, a2 := 0, a3 := a3, a4 := 0, a6 := 0,
    disc := a3 * a3 * a3 * (a1 * a1 * a1 - 27 * a3) }

/-- Vélu `3`-isogenous codomain `E'_{a₁,a₃} : y² + a₁ xy + a₃ y = x³ - 5 a₁ a₃ x - (a₁³ a₃ + 7 a₃²)`. -/
def tate3DualModel (a1 a3 : Int) : WeierstrassModel :=
  { label := "tate3_dual", a1 := a1, a2 := 0, a3 := a3,
    a4 := -5 * a1 * a3,
    a6 := -(a1 * a1 * a1 * a3 + 7 * a3 * a3),
    disc := a3 * (a1 * a1 * a1 - 27 * a3) * (a1 * a1 * a1 - 27 * a3) * (a1 * a1 * a1 - 27 * a3) }

/-- Cleared-denominator `x`-coordinate numerator of `ϕ₃`: `x³ + a₁ a₃ x + a₃²`. -/
def phi3XNum (a1 a3 x : Int) : Int :=
  x * x * x + a1 * a3 * x + a3 * a3

/-- Cleared-denominator `y`-coordinate numerator of `ϕ₃` (denominator `x³`). -/
def phi3YNum (a1 a3 x y : Int) : Int :=
  y * x * x * x - a1 * a1 * a3 * x * x - (a1 * a3 * y + 2 * a1 * a3 * a3) * x -
    (2 * a3 * a3 * y + a3 * a3 * a3)

/-- `ψ₃(x) / x` for the Tate normal form `E_{a₁,a₃}`. -/
def psi3Quot (a1 a3 x : Int) : Int :=
  3 * x * x * x + a1 * a1 * x * x + 3 * a1 * a3 * x + 3 * a3 * a3

/-- **Theorem 1:** Exact discriminant of `E_{a₁,a₃}` is `a₃³ (a₁³ - 27 a₃)`. -/
theorem tate3_disc_eq (a1 a3 : Int) :
    tateDisc (tate3Model a1 a3) = a3 * a3 * a3 * (a1 * a1 * a1 - 27 * a3) := by
  unfold tateDisc tate3Model
  dsimp only
  grind

/-- **Theorem 2 (Exponent-Swap Discriminant Duality):**
    `Δ(E'_{a₁,a₃}) = a₃ (a₁³ - 27 a₃)³` — swapping `(3, 1) ↔ (1, 3)`! -/
theorem velu3_dual_disc_law (a1 a3 : Int) :
    tateDisc (tate3DualModel a1 a3) =
      a3 * (a1 * a1 * a1 - 27 * a3) * (a1 * a1 * a1 - 27 * a3) * (a1 * a1 * a1 - 27 * a3) := by
  unfold tateDisc tate3DualModel
  dsimp only
  grind

/-- **Theorem 3 (Smooth Order-3 Origin):**
    `T = (0, 0)` lies on `E_{a₁,a₃}`, `-T = (0, -a₃)` lies on `E_{a₁,a₃}`,
    `∂F/∂y(0, 0) = a₃`, and `ψ₃(0) = 0`. -/
theorem velu3_origin_order3 (a1 a3 : Int) :
    weierstrassF (tate3Model a1 a3) 0 0 = 0 ∧
    negY (tate3Model a1 a3) 0 0 = -a3 ∧
    weierstrassF (tate3Model a1 a3) 0 (-a3) = 0 ∧
    psi3Of (tate3Model a1 a3) 0 = 0 := by
  unfold weierstrassF negY psi3Of b2Of b4Of b6Of b8Of tate3Model
  dsimp only
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- **Theorem 4 (Invariant Differential Pullback `ϕ₃* ω_{E'} = ω_E`):** -/
theorem velu3_differential_pullback (a1 a3 x y : Int) :
    2 * phi3YNum a1 a3 x y + a1 * x * phi3XNum a1 a3 x + a3 * x * x * x =
      (2 * y + a1 * x + a3) * (x * x * x - a1 * a3 * x - 2 * a3 * a3) := by
  unfold phi3YNum phi3XNum
  grind

/-- **Theorem 5 (Universal Vélu `3`-Isogeny Curve Preservation):**
    Every affine point `(x, y)` on `E_{a₁,a₃}` maps (with denominator `x²`, `x³`) onto `E'_{a₁,a₃}`! -/
theorem velu3_isogeny_preserves_curve (a1 a3 x y : Int)
    (hpt : weierstrassF (tate3Model a1 a3) x y = 0) :
    let Xn := phi3XNum a1 a3 x
    let Yn := phi3YNum a1 a3 x y
    let x2 := x * x
    let x3 := x * x * x
    let x6 := x3 * x3
    Yn * Yn + a1 * Xn * Yn * x + a3 * Yn * x3 -
      (Xn * Xn * Xn - 5 * a1 * a3 * Xn * x2 * x2 - (a1 * a3 * (a1 * a1) + 7 * a3 * a3) * x6) = 0 := by
  intro Xn Yn x2 x3 x6
  have hF : y * y + a1 * x * y + a3 * y - x * x * x = 0 := by
    unfold weierstrassF tate3Model at hpt
    dsimp only at hpt
    grind
  have hfac :
      Yn * Yn + a1 * Xn * Yn * x + a3 * Yn * x3 -
        (Xn * Xn * Xn - 5 * a1 * a3 * Xn * x2 * x2 - (a1 * a3 * (a1 * a1) + 7 * a3 * a3) * x6) =
      (x * x * x - a1 * a3 * x - 2 * a3 * a3) * (x * x * x - a1 * a3 * x - 2 * a3 * a3) *
        (y * y + a1 * x * y + a3 * y - x * x * x) := by
    dsimp only [Xn, Yn, x2, x3, x6, phi3XNum, phi3YNum]
    grind
  rw [hfac, hF, Int.mul_zero]

/-- **Theorem 6 (Universal Dual `3`-Isogeny Kernel Factorization):**
    Evaluates `ψ₃(E')(X) = 3 X⁴ + b₂ X³ + 3 b₄ X² + 3 b₆ X + b₈` at `X = s / 3` (cleared by `81`):
    `81 ψ₃(E')(s/3) = 3 (s + a₁²) (s³ - 81 a₁ a₃ s - 27 a₁³ a₃ - 729 a₃²)`. -/
theorem velu3_dual_psi3_factor (a1 a3 s : Int) :
    -- Evaluating `ψ₃(E')` at `X = s/3`, cleared by `81`:
    let Ep := tate3DualModel a1 a3
    3 * s * s * s * s + 3 * b2Of Ep * s * s * s + 27 * b4Of Ep * s * s +
      81 * b6Of Ep * s + 81 * b8Of Ep =
    3 * (s + a1 * a1) * (s * s * s - 81 * a1 * a3 * s - 27 * a1 * a1 * a1 * a3 - 729 * a3 * a3) := by
  intro Ep
  dsimp only [Ep]
  unfold tate3DualModel b2Of b4Of b6Of b8Of
  dsimp only
  grind

/-- **Theorem 7 (Exact Degree-9 Dual Composition Law `ϕ̂₃ ∘ ϕ₃ = [3]`):**
    Chaining Waves 45 (`f_w`), 49 (`ψ₃`), and 50 (`ψ₄_num`), proves the exact cleared-denominator
    identity `3 · ϕ̂₃(ϕ₃(x)) - 2 a₁² = 27 · x([3]P)` over `ℤ[a₁, a₃, x]`! -/
theorem velu3_dual_comp_eq_mult3 (a1 a3 x : Int) :
    let E := tate3Model a1 a3
    let q := psi3Quot a1 a3 x
    let fw := weierstrassCubic E x
    let p4 := psi4Num E x
    (3 * x * x * x - 2 * a1 * a1 * x * x + 3 * a1 * a3 * x + 3 * a3 * a3) * q * q +
      3 * a1 * (a1 * a1 * a1 - 27 * a3) * x * x * x * x * q -
      (a1 * a1 * a1 - 27 * a3) * (a1 * a1 * a1 - 27 * a3) * x * x * x * x * x * x =
    27 * (x * x * x * q * q - fw * p4) := by
  intro E q fw p4
  dsimp only [E, q, fw, p4]
  unfold tate3Model psi3Quot weierstrassCubic psi4Num b2Of b4Of b6Of b8Of
  dsimp only
  grind

/-- **Theorem 8 (Concrete 0-Axiom Witnesses incl. Rank-2 Non-CM `3`-Torsion Curves):**
    - `19a3 = Tate(2, 1)`: `Δ = -19`, `Δ' = -6859 = -19³`
    - `37b1 = Tate(4, 1)`: `Δ = 37`, `Δ' = 50653 = 37³`
    - **`4396c1 = Tate(4, 14)`** (`r=2, tors=3, tam: 9 → 3`): `Δ = -861616`, `Δ' = -433428016`
    - **`7733d1 = Tate(10, 11)`** (`r=2, tors=3, tam: 3 → 9`): `Δ = 935693`, `Δ' = 3821718197` -/
theorem velu3_flagship_witnesses :
    tateDisc (tate3Model 2 1) = -19 ∧
    tateDisc (tate3DualModel 2 1) = -6859 ∧
    tateDisc (tate3Model 4 1) = 37 ∧
    tateDisc (tate3DualModel 4 1) = 50653 ∧
    tateDisc (tate3Model 4 14) = -861616 ∧
    tateDisc (tate3DualModel 4 14) = -433428016 ∧
    tateDisc (tate3Model 10 11) = 935693 ∧
    tateDisc (tate3DualModel 10 11) = 3821718197 ∧
    weierstrassF (tate3Model 4 14) (-2) (-2) = 0 ∧
    weierstrassF (tate3Model 10 11) (-22) 121 = 0 := by
  decide

#print axioms tate3_disc_eq
#print axioms velu3_dual_disc_law
#print axioms velu3_origin_order3
#print axioms velu3_differential_pullback
#print axioms velu3_isogeny_preserves_curve
#print axioms velu3_dual_psi3_factor
#print axioms velu3_dual_comp_eq_mult3
#print axioms velu3_flagship_witnesses

end BSDCertVelu3Wave52
