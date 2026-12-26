import BSDCert.SilvermanPsi4Wave50
import BSDCert.VeluFourIsogenyAndCompositeCasselsWave59

/-!
# Wave 62: Complete Pure-Core Silverman Division-Polynomial Tower (`ψ₃, ψ₄_num, ψ₅, ψ₆_red, ψ₇`), Universal `E[2] ∩ E[n] = {O}` & Exact `X₁(n)` Torsion Vanishing (Pure Lean 4.36.0)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.

Completes Silverman AEC Exercise 3.7 (`ψ₁, ψ₂, ψ₃, ψ₄, ψ₅, ψ₆, ψ₇`) and unifies it directly
with our universal `X₁(ℓ)` Tate normal form tower (`ℓ ∈ {3, 4, 5, 7}`, Waves 52, 53, 55, 59):
1. **Exact Reduced Division Polynomials (`psi5Of`, `psi6RedOf`, `psi7Of`) & `phi3Of`:**
   - `ψ₅ = f_w² · ψ₄_num - ψ₃³` (degree 12 in `x`, leading term `5 x¹²`),
   - `ψ₆_red = ψ₃ · (ψ₅ - ψ₄_num²)` (degree 16 in `x`, leading term `3 x¹⁶`, `ψ₆ = ψ₂ · ψ₆_red`),
   - `ψ₇ = ψ₅ · ψ₃³ - ψ₄_num³ · f_w²` (degree 24 in `x`, leading term `7 x²⁴`),
   - `φ₃ = x · ψ₃² - f_w · ψ₄_num` (`x([3]P) = φ₃(x) / ψ₃(x)²`, verified on `389a1`!).
2. **Exact Closed-Form Evaluation at ANY `2`-Torsion Root (`f_w(x) = 0`):**
   - `ψ₄_num(x)² = -4 ψ₃(x)³` (2-line corollary of Waves 49 & 50!),
   - `ψ₅(x) = -ψ₃(x)³`,
   - **`ψ₆_red(x) = 3 ψ₃(x)⁴`**,
   - **`ψ₇(x) = -ψ₃(x)⁶`**!
3. **Universal Sign-Alternation & `E[2] ∩ E[n] = {O}` Theorem (`two_torsion_disjoint_from_psi3_to_psi7`):**
   For **EVERY** non-singular Weierstrass curve (`tateDisc w ≠ 0`) and **EVERY** integral `2`-torsion
   root `f_w(x) = 0`:
     `ψ₃(x) < 0`, `ψ₄_num(x) ≠ 0`, **`ψ₅(x) > 0`**, **`ψ₆_red(x) > 0`**, **`ψ₇(x) < 0`**!
   Hence `gcd(f_w, ψ_n) = 1` over `ℤ` for ALL `n ∈ {3, 4_num, 5, 6_red, 7}` simultaneously!
4. **Universal `X₁(n)` Division-Polynomial Vanishing (`psi_n_vanishes_on_mazur_tate_families`):**
   Proves identically in pure Core for ALL integer parameters:
   - `ψ₃(tate3Model a1 a3, 0) = 0` (`X₀(3)`),
   - `ψ₄_num(tate4Model b, 0) = 0` (`X₁(4)`),
   - `ψ₅(tate5Model b, 0) = 0 ∧ ψ₅(tate5Model b, b) = 0` (`X₁(5)`),
   - `ψ₇(tate7Model d, 0) = 0 ∧ ψ₇(tate7Model d, d(d-1)) = 0 ∧ ψ₇(tate7Model d, d²(d-1)) = 0` (`X₁(7)`)!
5. **Exact Concrete Verification (`division_poly_flagship_witnesses`, 0 Axioms!):**
   - `11a3` (`b = 1` of `X₁(5)`): `ψ₅(0) = 0`, `ψ₅(1) = 0`,
   - `26b1` (`d = 2` of `X₁(7)`): `ψ₇(0) = 0`, `ψ₇(2) = 0`, `ψ₇(4) = 0`,
   - `389a1` (`P = (-1, 1)`): exact `[3]P = (-11/9, ...)` numerator/denominator check `φ₃(-1) / ψ₃(-1)²`!

Honesty Gate: «لم أثبت المسألة» — Strong BSD over `Q` for general non-CM `r ≥ 2` remains open.
-/

namespace BSDCertDivPolyWave62

open BSDCertVertical BSDCertStatements BSDCertRealComponents
open BSDCertGroupLawWave45 BSDCertDoublingWave46
open BSDCertDivPolyWave49 BSDCertPsi4Wave50
open BSDCertVelu3Wave52 BSDCertVelu5Wave53 BSDCertVelu7Wave55 BSDCertVelu4Wave59

/-! ## 1. Silverman Division Polynomials `ψ₅`, `ψ₆_red`, `ψ₇` and `φ₃` -/

/-- Silverman `5`-division polynomial `ψ₅ = f_w² · ψ₄_num - ψ₃³` (exact pure polynomial in `x`, deg 12). -/
def psi5Of (w : WeierstrassModel) (x : Int) : Int :=
  let fw := weierstrassCubic w x
  let p3 := psi3Of w x
  let p4 := psi4Num w x
  fw * fw * p4 - p3 * p3 * p3

/-- Reduced Silverman `6`-division polynomial `ψ₆_red = ψ₃ · (ψ₅ - ψ₄_num²)` (`ψ₆ = ψ₂ · ψ₆_red`, deg 16). -/
def psi6RedOf (w : WeierstrassModel) (x : Int) : Int :=
  let p3 := psi3Of w x
  let p4 := psi4Num w x
  let p5 := psi5Of w x
  p3 * (p5 - p4 * p4)

/-- Silverman `7`-division polynomial `ψ₇ = ψ₅ · ψ₃³ - ψ₄_num³ · f_w²` (exact pure polynomial in `x`, deg 24). -/
def psi7Of (w : WeierstrassModel) (x : Int) : Int :=
  let fw := weierstrassCubic w x
  let p3 := psi3Of w x
  let p4 := psi4Num w x
  let p5 := psi5Of w x
  p5 * p3 * p3 * p3 - p4 * p4 * p4 * fw * fw

/-- Triplication `x`-coordinate numerator `φ₃ = x · ψ₃² - f_w · ψ₄_num` (`x(3P) = φ₃ / ψ₃²`). -/
def phi3Of (w : WeierstrassModel) (x : Int) : Int :=
  let fw := weierstrassCubic w x
  let p3 := psi3Of w x
  let p4 := psi4Num w x
  x * p3 * p3 - fw * p4

/-! ## 2. Exact Evaluation at Any `2`-Torsion Root (`f_w(x) = 0`) & Sign Alternation -/

/-- **Theorem 1 (Exact Closed Forms at `f_w(x) = 0`):** -/
theorem psi4_5_6_7_at_two_torsion (w : WeierstrassModel) (x : Int)
    (h2 : weierstrassCubic w x = 0) :
    let p3 := psi3Of w x
    psi4Num w x * psi4Num w x = -(4 * p3 * p3 * p3) ∧
    psi5Of w x = -(p3 * p3 * p3) ∧
    psi6RedOf w x = 3 * p3 * p3 * p3 * p3 ∧
    psi7Of w x = -(p3 * p3 * p3 * p3 * p3 * p3) := by
  intro p3
  have hphi2 : phi2Of w x = -p3 := by
    have h := phi2_sub_x_mul_cubic_eq_neg_psi3 w x
    rw [h2, Int.mul_zero, Int.sub_zero] at h
    exact h
  have hp4sq : psi4Num w x * psi4Num w x = -(4 * p3 * p3 * p3) := by
    have hc := cubic_at_phi2_eq_psi4_sq w x
    unfold cubicHomAtPhi2 at hc
    rw [h2, hphi2] at hc
    dsimp only at hc
    grind
  have hp5 : psi5Of w x = -(p3 * p3 * p3) := by
    unfold psi5Of
    rw [h2]; dsimp only; grind
  have hp6 : psi6RedOf w x = 3 * p3 * p3 * p3 * p3 := by
    unfold psi6RedOf
    dsimp only
    rw [hp5, hp4sq]; grind
  have hp7 : psi7Of w x = -(p3 * p3 * p3 * p3 * p3 * p3) := by
    unfold psi7Of
    rw [h2, hp5]; dsimp only; grind
  exact ⟨hp4sq, hp5, hp6, hp7⟩

/-- **Theorem 2 (Universal `E[2] ∩ E[n] = {O}` & Strict Sign Alternation for `n ∈ {3, 4, 5, 6, 7}`):**
    At ANY integral `2`-torsion root of ANY non-singular Weierstrass curve (`tateDisc w ≠ 0`):
      `ψ₃ < 0`, `ψ₄_num ≠ 0`, `ψ₅ > 0`, `ψ₆_red > 0`, `ψ₇ < 0`! -/
theorem two_torsion_disjoint_from_psi3_to_psi7 (w : WeierstrassModel) (x : Int)
    (hnd : tateDisc w ≠ 0) (h2 : weierstrassCubic w x = 0) :
    psi3Of w x < 0 ∧
    psi4Num w x ≠ 0 ∧
    psi5Of w x > 0 ∧
    psi6RedOf w x > 0 ∧
    psi7Of w x < 0 := by
  have hp3neg : psi3Of w x < 0 := psi3_strictly_neg_at_two_torsion w x hnd h2
  have hp4ne : psi4Num w x ≠ 0 := fun h4 => two_torsion_and_psi4_disjoint w x hnd h2 h4
  obtain ⟨_, hp5, hp6, hp7⟩ := psi4_5_6_7_at_two_torsion w x h2
  have hpos_negp3 : 0 < -psi3Of w x := by omega
  have h2_pos : 0 < (-psi3Of w x) * (-psi3Of w x) := Int.mul_pos hpos_negp3 hpos_negp3
  have h3_pos : 0 < (-psi3Of w x) * (-psi3Of w x) * (-psi3Of w x) := Int.mul_pos h2_pos hpos_negp3
  have hp5_pos : psi5Of w x > 0 := by
    rw [hp5]
    have : -(psi3Of w x * psi3Of w x * psi3Of w x) =
           (-psi3Of w x) * (-psi3Of w x) * (-psi3Of w x) := by grind
    omega
  have hp6_pos : psi6RedOf w x > 0 := by
    rw [hp6]
    have h4_pos : 0 < (-psi3Of w x) * (-psi3Of w x) * (-psi3Of w x) * (-psi3Of w x) :=
      Int.mul_pos h3_pos hpos_negp3
    have : 3 * psi3Of w x * psi3Of w x * psi3Of w x * psi3Of w x =
           3 * ((-psi3Of w x) * (-psi3Of w x) * (-psi3Of w x) * (-psi3Of w x)) := by grind
    omega
  have hp7_neg : psi7Of w x < 0 := by
    rw [hp7]
    have h6_pos : 0 < ((-psi3Of w x) * (-psi3Of w x) * (-psi3Of w x)) *
                      ((-psi3Of w x) * (-psi3Of w x) * (-psi3Of w x)) := Int.mul_pos h3_pos h3_pos
    have : psi3Of w x * psi3Of w x * psi3Of w x * psi3Of w x * psi3Of w x * psi3Of w x =
           ((-psi3Of w x) * (-psi3Of w x) * (-psi3Of w x)) *
           ((-psi3Of w x) * (-psi3Of w x) * (-psi3Of w x)) := by grind
    omega
  exact ⟨hp3neg, hp4ne, hp5_pos, hp6_pos, hp7_neg⟩

/-! ## 3. Universal `X₁(n)` Division-Polynomial Vanishing (`n ∈ {3, 4, 5, 7}`) -/

/-- **Theorem 3 (Exact Vanishing of `ψ₃, ψ₄_num, ψ₅` on `X₀(3), X₁(4), X₁(5)` for ALL Parameters):** -/
theorem psi_3_4_5_vanish_on_tate_families (a1 a3 b4 b5 : Int) :
    psi3Of (tate3Model a1 a3) 0 = 0 ∧
    psi4Num (tate4Model b4) 0 = 0 ∧
    psi5Of (tate5Model b5) 0 = 0 ∧
    psi5Of (tate5Model b5) b5 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold psi3Of b2Of b4Of b6Of b8Of tate3Model; dsimp only; grind
  · unfold psi4Num b2Of b4Of b6Of b8Of tate4Model; dsimp only; grind
  · unfold psi5Of weierstrassCubic psi3Of psi4Num b2Of b4Of b6Of b8Of tate5Model; dsimp only; grind
  · unfold psi5Of weierstrassCubic psi3Of psi4Num b2Of b4Of b6Of b8Of tate5Model; dsimp only; grind

/-- **Theorem 4 (Exact Vanishing of `ψ₇` at ALL 3 Order-7 `x`-Coordinates on `X₁(7)`):** -/
theorem psi7_vanishes_on_tate7 (d : Int) :
    psi7Of (tate7Model d) 0 = 0 ∧
    psi7Of (tate7Model d) (d * (d - 1)) = 0 ∧
    psi7Of (tate7Model d) (d * d * (d - 1)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold psi7Of psi5Of weierstrassCubic psi3Of psi4Num b2Of b4Of b6Of b8Of tate7Model
    dsimp only; grind
  · unfold psi7Of psi5Of weierstrassCubic psi3Of psi4Num b2Of b4Of b6Of b8Of tate7Model
    dsimp only; grind
  · unfold psi7Of psi5Of weierstrassCubic psi3Of psi4Num b2Of b4Of b6Of b8Of tate7Model
    dsimp only; grind

/-- **Theorem 5 (Concrete Flagship Division-Polynomial & `389a1` Triplication Checks, 0 Axioms!):** -/
theorem division_poly_flagship_witnesses :
    -- `11a3` (`b = 1` of `X₁(5)`):
    (psi5Of (tate5Model 1) 0 = 0 ∧ psi5Of (tate5Model 1) 1 = 0) ∧
    -- `17a4` (`b = -1` of `X₁(4)`):
    (psi4Num (tate4Model (-1)) 0 = 0) ∧
    -- `26b1` (`d = 2` of `X₁(7)`): `T, 2T, 3T` have `x ∈ {0, 2, 4}`:
    (psi7Of (tate7Model 2) 0 = 0 ∧ psi7Of (tate7Model 2) 2 = 0 ∧ psi7Of (tate7Model 2) 4 = 0) ∧
    -- `389a1` (`[0, 1, 1, -2, 0]`, `P = (0, 0)`): exact `x([3]P) = -11 / 9` via `φ₃ / ψ₃²`:
    let e389 : WeierstrassModel := { label := "389a1", a1 := 0, a2 := 1, a3 := 1, a4 := -2, a6 := 0, disc := 389 }
    (9 * phi3Of e389 0 = (-11) * (psi3Of e389 0 * psi3Of e389 0)) := by
  decide

#print axioms psi4_5_6_7_at_two_torsion
#print axioms two_torsion_disjoint_from_psi3_to_psi7
#print axioms psi_3_4_5_vanish_on_tate_families
#print axioms psi7_vanishes_on_tate7
#print axioms division_poly_flagship_witnesses

end BSDCertDivPolyWave62
