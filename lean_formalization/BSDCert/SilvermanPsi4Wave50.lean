import BSDCert.DivisionPolyPsi3Wave49

/-!
# Wave 50: Silverman `4`-Division Factor `ψ₄_num(x)`, Universal `f_w(x(2P)) = ψ₄_num(x)²/f_w(x)³` & `gcd(f_w, ψ₄_num) = 1` (Pure Lean 4.36.0)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.

Completes our pure-Core Silverman AEC III.1–III.4 milestone (Waves 45–50):
1. **Exact Abstract `(b₂, b₄, b₆, b₈)` Syzygy (`psi4_sq_syzygy_abstract`):**
   `4 φ₂³ + b₂ φ₂² f_w + 2 b₄ φ₂ f_w² + b₆ f_w³ - ψ₄_num² = Q(x) * (4 b₈ - (b₂ b₆ - b₄²))`.
2. **Exact Universal `ψ₄_num²` Identity (`cubic_at_phi2_eq_psi4_sq`):**
   For EVERY `w : WeierstrassModel` and `x : Int`,
     `4 φ₂(x)³ + b₂ φ₂(x)² f_w(x) + 2 b₄ φ₂(x) f_w(x)² + b₆ f_w(x)³ = ψ₄_num(x)²`,
   proving `f_w(x(2P)) = ψ₄_num(x)² / f_w(x)³` identically!
3. **Exact Order-4 Criterion (`four_torsion_iff_psi4_zero`):**
   `4 φ₂³ + b₂ φ₂² f_w + 2 b₄ φ₂ f_w² + b₆ f_w³ = 0 ↔ ψ₄_num(x) = 0`.
4. **Universal `f_w` vs `ψ₄_num` Disjointness (`two_torsion_and_psi4_disjoint`):**
   If `tateDisc w ≠ 0`, NO integral `x` satisfies both `f_w(x) = 0` and `ψ₄_num(x) = 0`!
   (3-line proof chaining Waves 45, 49, and 50: `ψ₄_num = 0 ∧ f_w = 0 ⇒ 4 φ₂³ = 0 ⇒ φ₂ = 0 ⇒ ψ₃ = 0 ⇒ False`!)
5. **Exact Concrete Verification:**
   - `226005g3` (`r=2, #Sha=4, tors=4`) order-4 generator `x = 315`: `ψ₄_num(315) = 0 ∧ f_w(315) ≠ 0 ∧ ψ₃(315) ≠ 0`!
   - `194040co6` (`r=2, #Sha=4, tors=2`) 2-torsion root `x = -12334`: `f_w(-12334) = 0 ∧ ψ₄_num(-12334) ≠ 0`!

Honesty Gate: «لم أثبت المسألة» — Strong BSD over `Q` for general non-CM `r ≥ 2` remains open.
-/

namespace BSDCertPsi4Wave50

open BSDCertVertical BSDCertStatements BSDCertRealComponents BSDCertGroupLawWave45
open BSDCertDoublingWave46 BSDCertDivPolyWave49

/-- Silverman AEC III.1.1 / Exercise 3.7: degree-6 factor `ψ₄_num(x)` of `ψ₄(x, y)`. -/
def psi4Num (w : WeierstrassModel) (x : Int) : Int :=
  2 * x * x * x * x * x * x +
  b2Of w * x * x * x * x * x +
  5 * b4Of w * x * x * x * x +
  10 * b6Of w * x * x * x +
  10 * b8Of w * x * x +
  (b2Of w * b8Of w - b4Of w * b6Of w) * x +
  (b4Of w * b8Of w - b6Of w * b6Of w)

/-- Cleared-denominator cubic `f_w(φ₂(x) / f_w(x)) * f_w(x)³`. -/
def cubicHomAtPhi2 (w : WeierstrassModel) (x : Int) : Int :=
  let φ := phi2Of w x
  let f := weierstrassCubic w x
  4 * φ * φ * φ + b2Of w * φ * φ * f + 2 * b4Of w * φ * f * f + b6Of w * f * f * f

/-- **Exact Abstract Syzygy Quotient in `ℤ[b₂, b₄, b₆, b₈, x]`:**
    Avoids unfolding `b2, b4, b6, b8` into `a1..a6` so the degree-12 check completes instantaneously! -/
theorem psi4_sq_syzygy_abstract (b2 b4 b6 b8 x : Int) :
    let fw   := 4 * x * x * x + b2 * x * x + 2 * b4 * x + b6
    let phi2 := x * x * x * x - b4 * x * x - 2 * b6 * x - b8
    let psi4 := 2 * x * x * x * x * x * x + b2 * x * x * x * x * x +
                5 * b4 * x * x * x * x + 10 * b6 * x * x * x + 10 * b8 * x * x +
                (b2 * b8 - b4 * b6) * x + (b4 * b8 - b6 * b6)
    let Q    := -13 * x * x * x * x * x * x * x * x -
                8 * b2 * x * x * x * x * x * x * x +
                (-b2 * b2 - 28 * b4) * x * x * x * x * x * x +
                (-6 * b4 * b2 - 38 * b6) * x * x * x * x * x +
                (-7 * b6 * b2 + (-8 * b4 * b4 - 22 * b8)) * x * x * x * x +
                (-4 * b8 * b2 - 16 * b6 * b4) * x * x * x +
                (-8 * b8 * b4 - 7 * b6 * b6) * x * x -
                6 * b8 * b6 * x - b8 * b8
    (4 * phi2 * phi2 * phi2 + b2 * phi2 * phi2 * fw + 2 * b4 * phi2 * fw * fw + b6 * fw * fw * fw) -
      psi4 * psi4 = Q * (4 * b8 - (b2 * b6 - b4 * b4)) := by
  intro fw phi2 psi4 Q
  -- Compare via `x`-powers: write both sides with `let` collapsed via `dsimp`, fast `grind` in 1 variable `x`
  dsimp only [fw, phi2, psi4, Q]
  grind

/-- **Universal Cleared-Denominator `f_w(x(2P)) = ψ₄_num(x)² / f_w(x)³` Identity:** -/
theorem cubic_at_phi2_eq_psi4_sq (w : WeierstrassModel) (x : Int) :
    cubicHomAtPhi2 w x = psi4Num w x * psi4Num w x := by
  have hsyz := psi4_sq_syzygy_abstract (b2Of w) (b4Of w) (b6Of w) (b8Of w) x
  dsimp only at hsyz
  have hb8 : 4 * b8Of w - (b2Of w * b6Of w - b4Of w * b4Of w) = 0 := by
    have := four_mul_b8_eq w; omega
  rw [hb8, Int.mul_zero] at hsyz
  unfold cubicHomAtPhi2 psi4Num phi2Of weierstrassCubic
  dsimp only
  omega

/-- **Exact Order-4 Criterion (`f_w(φ₂/f_w) = 0 ↔ ψ₄_num(x) = 0`):** -/
theorem four_torsion_iff_psi4_zero (w : WeierstrassModel) (x : Int) :
    cubicHomAtPhi2 w x = 0 ↔ psi4Num w x = 0 := by
  rw [cubic_at_phi2_eq_psi4_sq]
  constructor
  · intro h; exact (Int.mul_eq_zero.mp h).elim id id
  · intro h; simp [h]

/-- **Universal `f_w` vs `ψ₄_num` Disjointness (`Δ ≠ 0`):**
    Chaining Waves 45, 49, and 50: `f_w = 0 ∧ ψ₄_num = 0 ⇒ 4 φ₂³ = 0 ⇒ φ₂ = 0 ⇒ ψ₃ = 0 ⇒ False`! -/
theorem two_torsion_and_psi4_disjoint (w : WeierstrassModel) (x : Int)
    (hdisc : tateDisc w ≠ 0)
    (hfw : weierstrassCubic w x = 0)
    (hpsi4 : psi4Num w x = 0) : False := by
  have hhom : cubicHomAtPhi2 w x = 0 := (four_torsion_iff_psi4_zero w x).mpr hpsi4
  unfold cubicHomAtPhi2 at hhom
  dsimp only at hhom
  rw [hfw] at hhom
  simp only [Int.mul_zero, Int.add_zero] at hhom
  have hphi0 : phi2Of w x = 0 := by
    rcases Int.mul_eq_zero.mp hhom with h12 | h3
    · rcases Int.mul_eq_zero.mp h12 with h1 | h2
      · exact (Int.mul_eq_zero.mp h1).elim (fun h4 => absurd h4 (by decide)) id
      · exact h2
    · exact h3
  have hpsi3_eq := phi2_sub_x_mul_cubic_eq_neg_psi3 w x
  rw [hphi0, hfw] at hpsi3_eq
  have hpsi3 : psi3Of w x = 0 := by omega
  exact two_torsion_and_three_torsion_disjoint w x hdisc hfw hpsi3

/-- **Concrete Flagship Witnesses:**
    - `226005g3` (`r=2, #Sha=4, tors=4`) at `P = (315, 3563)`: `ψ₄_num(315) = 0`, `f_w(315) ≠ 0`, `ψ₃(315) ≠ 0`.
    - `194040co6` (`r=2, #Sha=4, tors=2`) at `x = -12334`: `f_w(-12334) = 0`, `ψ₄_num(-12334) ≠ 0`. -/
theorem flagship_psi4_witnesses :
    psi4Num archModel226005g3 315 = 0 ∧
    weierstrassCubic archModel226005g3 315 ≠ 0 ∧
    psi3Of archModel226005g3 315 ≠ 0 ∧
    weierstrassCubic archModel194040co6 (-12334) = 0 ∧
    psi4Num archModel194040co6 (-12334) ≠ 0 := by
  decide

#print axioms psi4_sq_syzygy_abstract
#print axioms cubic_at_phi2_eq_psi4_sq
#print axioms four_torsion_iff_psi4_zero
#print axioms two_torsion_and_psi4_disjoint
#print axioms flagship_psi4_witnesses

end BSDCertPsi4Wave50
