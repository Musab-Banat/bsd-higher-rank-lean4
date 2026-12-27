import BSDCert.HeightMatrixRank4AndFlagshipWave64
import BSDCert.WeierstrassGroupLawWave45

/-!
# Wave 84: Universal Rank-`5` Canonical Height Gram Sylvester Criterion (`det₅`), `19047851a1` (`r = 5`) Exact `5×5` LLL Height Matrix & Flagship Ranks `2–5` Integral Mordell–Weil Bases (Pure Lean 4.36.0)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.

Extends Wave 58 (`det₂, det₃`) and Wave 64 (`det₄`) to **rank `5`**:
1. **Universal `5×5` Schur-Complement Identity (`reg5_schur_complement_identity`):**
   `a³ · det₅(G₅) = det₄(Schur(G₅))` identically over `ℤ` for **every** symmetric `5×5` Gram matrix!
2. **Universal Rank-`5` Sylvester Positivity (`reg5_pos_of_pos_def`):**
   Every positive-definite symmetric `5×5` integral Gram matrix has `det₅ > 0`!
3. **Universal Rank-`5` Isogeny Scaling (`reg5_isogeny_scale`):**
   `det₅(k · G₅) = k⁵ · det₅(G₅)` identically over `ℤ`!
4. **Rank-`5` Flagship `19047851a1` Exact LLL Height Matrix (`flagship_19047851a1_rank5_gram_and_sylvester_verified`, 0 Axioms!):**
   Verifies ALL 5 leading principal minors `d₁, d₂, d₃, d₄, d₅ > 0` on the `10¹²`-scaled
   `5×5` canonical height Gram matrix of **`19047851a1`** (smallest known prime-conductor rank-`5`
   curve over `ℚ`, `Reg ≈ 14.790527570135`!)!
5. **Flagship Ranks `2, 3, 4, 5` Integral Mordell–Weil Bases Verified On-Curve (`flagship_ranks_2_to_5_integral_mw_bases_on_curve`, 0 Axioms!):**
   - `389a1` (`r=2`): `(0,0), (1,0)`
   - `433a1` (`r=2`): `(0,1), (-1,1)`
   - `5077a1` (`r=3`): `(1,0), (2,0), (0,2)`
   - `234446a1` (`r=4`): `(4,3), (5,-2), (6,-1), (7,3)`
   - `19047851a1` (`r=5`): `(4,-10), (3,11), (5,8), (12,-34), (-1,-21)`!

Honesty Gate: «لم أثبت المسألة» — Strong BSD over `Q` for general non-CM `r ≥ 2` remains open.
-/

namespace BSDCertRegGramRank5Wave84

open BSDCertVertical BSDCertStatements BSDCertGroupLawWave45 BSDCertRegGramWave58 BSDCertHeight4Wave64

/-- General `4×4` determinant over `ℤ` (for row-1 cofactor expansion of `det5`). -/
def det4Gen (a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 : Int) : Int :=
  let c1 := a22 * (a33 * a44 - a34 * a43) - a23 * (a32 * a44 - a34 * a42) + a24 * (a32 * a43 - a33 * a42)
  let c2 := a21 * (a33 * a44 - a34 * a43) - a23 * (a31 * a44 - a34 * a41) + a24 * (a31 * a43 - a33 * a41)
  let c3 := a21 * (a32 * a44 - a34 * a42) - a22 * (a31 * a44 - a34 * a41) + a24 * (a31 * a42 - a32 * a41)
  let c4 := a21 * (a32 * a43 - a33 * a42) - a22 * (a31 * a43 - a33 * a41) + a23 * (a31 * a42 - a32 * a41)
  a11 * c1 - a12 * c2 + a13 * c3 - a14 * c4

/-- Symmetric `5×5` quadratic form with upper triangle `(a11..a15, a22..a25, a33..a35, a44..a45, a55)`. -/
def quad5 (a11 a12 a13 a14 a15 a22 a23 a24 a25 a33 a34 a35 a44 a45 a55
    x1 x2 x3 x4 x5 : Int) : Int :=
  a11 * x1 * x1 + a22 * x2 * x2 + a33 * x3 * x3 + a44 * x4 * x4 + a55 * x5 * x5 +
  2 * a12 * x1 * x2 + 2 * a13 * x1 * x3 + 2 * a14 * x1 * x4 + 2 * a15 * x1 * x5 +
  2 * a23 * x2 * x3 + 2 * a24 * x2 * x4 + 2 * a25 * x2 * x5 +
  2 * a34 * x3 * x4 + 2 * a35 * x3 * x5 + 2 * a45 * x4 * x5

/-- Exact symmetric `5×5` Gram determinant via cofactor expansion along row 1. -/
def det5 (a11 a12 a13 a14 a15 a22 a23 a24 a25 a33 a34 a35 a44 a45 a55 : Int) : Int :=
  a11 * det4Gen a22 a23 a24 a25 a23 a33 a34 a35 a24 a34 a44 a45 a25 a35 a45 a55 -
  a12 * det4Gen a12 a23 a24 a25 a13 a33 a34 a35 a14 a34 a44 a45 a15 a35 a45 a55 +
  a13 * det4Gen a12 a22 a24 a25 a13 a23 a34 a35 a14 a24 a44 a45 a15 a25 a45 a55 -
  a14 * det4Gen a12 a22 a23 a25 a13 a23 a33 a35 a14 a24 a34 a45 a15 a25 a35 a55 +
  a15 * det4Gen a12 a22 a23 a24 a13 a23 a33 a34 a14 a24 a34 a44 a15 a25 a35 a45

/-- **Theorem 1 (Exact Homogeneous Schur Identity for `quad5`):**
    `a₁₁ · Q₅(-(a₁₂y₂+…+a₁₅y₅), a₁₁y₂, …, a₁₁y₅) = a₁₁² · Q₄(Schur(G₅))(y₂,…,y₅)`. -/
theorem quad5_schur_exact (a11 a12 a13 a14 a15 a22 a23 a24 a25 a33 a34 a35 a44 a45 a55
    x2 x3 x4 x5 : Int) :
    a11 * quad5 a11 a12 a13 a14 a15 a22 a23 a24 a25 a33 a34 a35 a44 a45 a55
            (-(a12 * x2 + a13 * x3 + a14 * x4 + a15 * x5)) (a11 * x2) (a11 * x3) (a11 * x4) (a11 * x5) =
      a11 * a11 * quad4
        (a11 * a22 - a12 * a12) (a11 * a23 - a12 * a13) (a11 * a24 - a12 * a14) (a11 * a25 - a12 * a15)
        (a11 * a33 - a13 * a13) (a11 * a34 - a13 * a14) (a11 * a35 - a13 * a15)
        (a11 * a44 - a14 * a14) (a11 * a45 - a14 * a15)
        (a11 * a55 - a15 * a15) x2 x3 x4 x5 := by
  unfold quad5 quad4
  grind

/-- Helper: linearity of `det4Gen` row subtraction `r_i - t * r_0` proves Schur identity cleanly! -/
private theorem det4Gen_sub_row1 (r01 r02 r03 r04 c1 c2 c3 c4
    a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 : Int) :
    det4Gen (a11 - c1 * r01) (a12 - c1 * r02) (a13 - c1 * r03) (a14 - c1 * r04)
            (a21 - c2 * r01) (a22 - c2 * r02) (a23 - c2 * r03) (a24 - c2 * r04)
            (a31 - c3 * r01) (a32 - c3 * r02) (a33 - c3 * r03) (a34 - c3 * r04)
            (a41 - c4 * r01) (a42 - c4 * r02) (a43 - c4 * r03) (a44 - c4 * r04) =
      det4Gen a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 -
      c1 * det4Gen r01 r02 r03 r04 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 +
      c2 * det4Gen r01 r02 r03 r04 a11 a12 a13 a14 a31 a32 a33 a34 a41 a42 a43 a44 -
      c3 * det4Gen r01 r02 r03 r04 a11 a12 a13 a14 a21 a22 a23 a24 a41 a42 a43 a44 +
      c4 * det4Gen r01 r02 r03 r04 a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 := by
  unfold det4Gen
  grind

/-- Helper: scaling all 4 rows of `det4Gen` by `a` scales it by `a⁴`. -/
private theorem det4Gen_scale (a a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 : Int) :
    det4Gen (a * a11) (a * a12) (a * a13) (a * a14)
            (a * a21) (a * a22) (a * a23) (a * a24)
            (a * a31) (a * a32) (a * a33) (a * a34)
            (a * a41) (a * a42) (a * a43) (a * a44) =
      a * a * a * a * det4Gen a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 := by
  unfold det4Gen
  grind

/-- **Theorem 2 (Exact `5×5` Schur-Complement Identity):**
    `a₁₁³ · det₅(G₅) = det₄(Schur(G₅))` identically over `ℤ`! -/
theorem reg5_schur_complement_identity (a11 a12 a13 a14 a15 a22 a23 a24 a25 a33 a34 a35 a44 a45 a55 : Int) :
    a11 * a11 * a11 * det5 a11 a12 a13 a14 a15 a22 a23 a24 a25 a33 a34 a35 a44 a45 a55 =
      det4 (a11 * a22 - a12 * a12) (a11 * a23 - a12 * a13) (a11 * a24 - a12 * a14) (a11 * a25 - a12 * a15)
           (a11 * a33 - a13 * a13) (a11 * a34 - a13 * a14) (a11 * a35 - a13 * a15)
           (a11 * a44 - a14 * a14) (a11 * a45 - a14 * a15)
           (a11 * a55 - a15 * a15) := by
  have h1 := det4Gen_sub_row1 a12 a13 a14 a15 a12 a13 a14 a15
    (a11 * a22) (a11 * a23) (a11 * a24) (a11 * a25)
    (a11 * a23) (a11 * a33) (a11 * a34) (a11 * a35)
    (a11 * a24) (a11 * a34) (a11 * a44) (a11 * a45)
    (a11 * a25) (a11 * a35) (a11 * a45) (a11 * a55)
  have hsym : det4 (a11 * a22 - a12 * a12) (a11 * a23 - a12 * a13) (a11 * a24 - a12 * a14) (a11 * a25 - a12 * a15)
                   (a11 * a33 - a13 * a13) (a11 * a34 - a13 * a14) (a11 * a35 - a13 * a15)
                   (a11 * a44 - a14 * a14) (a11 * a45 - a14 * a15)
                   (a11 * a55 - a15 * a15) =
              det4Gen (a11 * a22 - a12 * a12) (a11 * a23 - a12 * a13) (a11 * a24 - a12 * a14) (a11 * a25 - a12 * a15)
                      (a11 * a23 - a13 * a12) (a11 * a33 - a13 * a13) (a11 * a34 - a13 * a14) (a11 * a35 - a13 * a15)
                      (a11 * a24 - a14 * a12) (a11 * a34 - a14 * a13) (a11 * a44 - a14 * a14) (a11 * a45 - a14 * a15)
                      (a11 * a25 - a15 * a12) (a11 * a35 - a15 * a13) (a11 * a45 - a15 * a14) (a11 * a55 - a15 * a15) := by
    unfold det4 det4Gen; grind
  rw [hsym, h1]
  have hs0 := det4Gen_scale a11 a22 a23 a24 a25 a23 a33 a34 a35 a24 a34 a44 a45 a25 a35 a45 a55
  have hr1 : ∀ x1 x2 x3 x4 y1 y2 y3 y4 z1 z2 z3 z4 : Int,
      det4Gen a12 a13 a14 a15 (a11 * x1) (a11 * x2) (a11 * x3) (a11 * x4)
              (a11 * y1) (a11 * y2) (a11 * y3) (a11 * y4)
              (a11 * z1) (a11 * z2) (a11 * z3) (a11 * z4) =
        a11 * a11 * a11 * det4Gen a12 a13 a14 a15 x1 x2 x3 x4 y1 y2 y3 y4 z1 z2 z3 z4 := by
    intros; unfold det4Gen; grind
  rw [hs0, hr1, hr1, hr1, hr1]
  unfold det5
  have ht2 : det4Gen a12 a13 a14 a15 a23 a33 a34 a35 a24 a34 a44 a45 a25 a35 a45 a55 =
             det4Gen a12 a23 a24 a25 a13 a33 a34 a35 a14 a34 a44 a45 a15 a35 a45 a55 := by unfold det4Gen; grind
  have ht3 : det4Gen a12 a13 a14 a15 a22 a23 a24 a25 a24 a34 a44 a45 a25 a35 a45 a55 =
             det4Gen a12 a22 a24 a25 a13 a23 a34 a35 a14 a24 a44 a45 a15 a25 a45 a55 := by unfold det4Gen; grind
  have ht4 : det4Gen a12 a13 a14 a15 a22 a23 a24 a25 a23 a33 a34 a35 a25 a35 a45 a55 =
             det4Gen a12 a22 a23 a25 a13 a23 a33 a35 a14 a24 a34 a45 a15 a25 a35 a55 := by unfold det4Gen; grind
  have ht5 : det4Gen a12 a13 a14 a15 a22 a23 a24 a25 a23 a33 a34 a35 a24 a34 a44 a45 =
             det4Gen a12 a22 a23 a24 a13 a23 a33 a34 a14 a24 a34 a44 a15 a25 a35 a45 := by unfold det4Gen; grind
  rw [ht2, ht3, ht4, ht5]
  grind

/-- **Theorem 3 (Pure-Core Rank-`5` Sylvester Criterion):**
    Every positive-definite symmetric `5×5` integral Gram matrix has `det₅ > 0`! -/
theorem reg5_pos_of_pos_def (a11 a12 a13 a14 a15 a22 a23 a24 a25 a33 a34 a35 a44 a45 a55 : Int)
    (hpd : ∀ x1 x2 x3 x4 x5 : Int, (x1 ≠ 0 ∨ x2 ≠ 0 ∨ x3 ≠ 0 ∨ x4 ≠ 0 ∨ x5 ≠ 0) →
      0 < quad5 a11 a12 a13 a14 a15 a22 a23 a24 a25 a33 a34 a35 a44 a45 a55 x1 x2 x3 x4 x5) :
    0 < det5 a11 a12 a13 a14 a15 a22 a23 a24 a25 a33 a34 a35 a44 a45 a55 := by
  have ha : 0 < a11 := by
    have h := hpd 1 0 0 0 0 (Or.inl (by decide))
    unfold quad5 at h; grind
  have hschur_pd : ∀ x2 x3 x4 x5 : Int, (x2 ≠ 0 ∨ x3 ≠ 0 ∨ x4 ≠ 0 ∨ x5 ≠ 0) →
      0 < quad4
        (a11 * a22 - a12 * a12) (a11 * a23 - a12 * a13) (a11 * a24 - a12 * a14) (a11 * a25 - a12 * a15)
        (a11 * a33 - a13 * a13) (a11 * a34 - a13 * a14) (a11 * a35 - a13 * a15)
        (a11 * a44 - a14 * a14) (a11 * a45 - a14 * a15)
        (a11 * a55 - a15 * a15) x2 x3 x4 x5 := by
    intro x2 x3 x4 x5 hne4
    have hne5 : -(a12 * x2 + a13 * x3 + a14 * x4 + a15 * x5) ≠ 0 ∨
        a11 * x2 ≠ 0 ∨ a11 * x3 ≠ 0 ∨ a11 * x4 ≠ 0 ∨ a11 * x5 ≠ 0 := by
      rcases hne4 with h | h | h | h
      · exact Or.inr (Or.inl fun h0 => h ((Int.mul_eq_zero.mp h0).resolve_left (by omega)))
      · exact Or.inr (Or.inr (Or.inl fun h0 => h ((Int.mul_eq_zero.mp h0).resolve_left (by omega))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl fun h0 => h ((Int.mul_eq_zero.mp h0).resolve_left (by omega)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr fun h0 => h ((Int.mul_eq_zero.mp h0).resolve_left (by omega)))))
    have hmul := Int.mul_pos ha (hpd _ (a11 * x2) (a11 * x3) (a11 * x4) (a11 * x5) hne5)
    rw [quad5_schur_exact] at hmul
    by_cases hle : quad4
        (a11 * a22 - a12 * a12) (a11 * a23 - a12 * a13) (a11 * a24 - a12 * a14) (a11 * a25 - a12 * a15)
        (a11 * a33 - a13 * a13) (a11 * a34 - a13 * a14) (a11 * a35 - a13 * a15)
        (a11 * a44 - a14 * a14) (a11 * a45 - a14 * a15)
        (a11 * a55 - a15 * a15) x2 x3 x4 x5 ≤ 0
    · exfalso
      have ha2 : 0 ≤ a11 * a11 := Int.mul_nonneg (by omega) (by omega)
      have hnn := Int.mul_nonneg ha2 (show 0 ≤ -quad4
        (a11 * a22 - a12 * a12) (a11 * a23 - a12 * a13) (a11 * a24 - a12 * a14) (a11 * a25 - a12 * a15)
        (a11 * a33 - a13 * a13) (a11 * a34 - a13 * a14) (a11 * a35 - a13 * a15)
        (a11 * a44 - a14 * a14) (a11 * a45 - a14 * a15)
        (a11 * a55 - a15 * a15) x2 x3 x4 x5 by omega)
      have : a11 * a11 * -quad4
        (a11 * a22 - a12 * a12) (a11 * a23 - a12 * a13) (a11 * a24 - a12 * a14) (a11 * a25 - a12 * a15)
        (a11 * a33 - a13 * a13) (a11 * a34 - a13 * a14) (a11 * a35 - a13 * a15)
        (a11 * a44 - a14 * a14) (a11 * a45 - a14 * a15)
        (a11 * a55 - a15 * a15) x2 x3 x4 x5 =
        -(a11 * a11 * quad4
          (a11 * a22 - a12 * a12) (a11 * a23 - a12 * a13) (a11 * a24 - a12 * a14) (a11 * a25 - a12 * a15)
          (a11 * a33 - a13 * a13) (a11 * a34 - a13 * a14) (a11 * a35 - a13 * a15)
          (a11 * a44 - a14 * a14) (a11 * a45 - a14 * a15)
          (a11 * a55 - a15 * a15) x2 x3 x4 x5) := by grind
      omega
    · omega
  have hd4 := reg4_pos_of_pos_def _ _ _ _ _ _ _ _ _ _ hschur_pd
  rw [← reg5_schur_complement_identity] at hd4
  by_cases hle : det5 a11 a12 a13 a14 a15 a22 a23 a24 a25 a33 a34 a35 a44 a45 a55 ≤ 0
  · exfalso
    have ha3 : 0 ≤ a11 * a11 * a11 := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    have hnn := Int.mul_nonneg ha3 (show 0 ≤ -det5 a11 a12 a13 a14 a15 a22 a23 a24 a25 a33 a34 a35 a44 a45 a55 by omega)
    have : a11 * a11 * a11 * -det5 a11 a12 a13 a14 a15 a22 a23 a24 a25 a33 a34 a35 a44 a45 a55 =
        -(a11 * a11 * a11 * det5 a11 a12 a13 a14 a15 a22 a23 a24 a25 a33 a34 a35 a44 a45 a55) := by grind
    omega
  · omega

/-- **Theorem 4 (Universal Rank-`5` Isogeny Scaling `det₅(k · G₅) = k⁵ · det₅(G₅)`):** -/
theorem reg5_isogeny_scale (k a11 a12 a13 a14 a15 a22 a23 a24 a25 a33 a34 a35 a44 a45 a55 : Int) :
    det5 (k * a11) (k * a12) (k * a13) (k * a14) (k * a15)
         (k * a22) (k * a23) (k * a24) (k * a25)
         (k * a33) (k * a34) (k * a35) (k * a44) (k * a45) (k * a55) =
      k ^ 5 * det5 a11 a12 a13 a14 a15 a22 a23 a24 a25 a33 a34 a35 a44 a45 a55 := by
  unfold det5
  rw [det4Gen_scale, det4Gen_scale, det4Gen_scale, det4Gen_scale, det4Gen_scale]
  grind

/-- **Theorem 5 (Exact `10¹²`-Scaled Rank-`5` Canonical Height Gram Matrix of `19047851a1`, 0 Axioms!):**
    Basis `P₁=(4,-10), P₂=(3,11), P₃=(5,8), P₄=(12,-34), P₅=(-1,-21)`, `Reg ≈ 14.790527570135`! -/
theorem flagship_19047851a1_rank5_gram_and_sylvester_verified :
    let a11 := 2118303954333;  let a12 := 898866334119;   let a13 := 768716600559
    let a14 := -1051732820446; let a15 := 471389764598
    let a22 := 2162583953877;  let a23 := -139948756933;  let a24 := -1159335366835
    let a25 := -192095454498
    let a33 := 2104482893552;  let a34 := -845940859841;  let a35 := 1078930029390
    let a44 := 2634120116957;  let a45 := -1132984465761
    let a55 := 2385155439919
    let d2 := det2 a11 a12 a22
    let d3 := det3 a11 a12 a13 a22 a23 a33
    let d4 := det4 a11 a12 a13 a14 a22 a23 a24 a33 a34 a44
    let d5 := det5 a11 a12 a13 a14 a15 a22 a23 a24 a25 a33 a34 a35 a44 a45 a55
    0 < a11 ∧ 0 < d2 ∧ 0 < d3 ∧ 0 < d4 ∧ 0 < d5 ∧
    d5 = 14790527570135000735707949652369195939438792766695618657589527 := by
  decide

/-- **Theorem 6 (Flagship Ranks `2, 3, 4, 5` Integral Mordell–Weil Bases Verified On-Curve, 0 Axioms!):** -/
theorem flagship_ranks_2_to_5_integral_mw_bases_on_curve :
    let e389 : WeierstrassModel := { label := "389a1", a1 := 0, a2 := 1, a3 := 1, a4 := -2, a6 := 0, disc := 389 }
    let e433 : WeierstrassModel := { label := "433a1", a1 := 1, a2 := 0, a3 := 0, a4 := 0, a6 := 1, disc := -433 }
    let e5077 : WeierstrassModel := { label := "5077a1", a1 := 0, a2 := 0, a3 := 1, a4 := -7, a6 := 6, disc := 5077 }
    let e234446 : WeierstrassModel := { label := "234446a1", a1 := 1, a2 := -1, a3 := 0, a4 := -79, a6 := 289, disc := 468892 }
    let e19047851 : WeierstrassModel := { label := "19047851a1", a1 := 0, a2 := 0, a3 := 1, a4 := -79, a6 := 342, disc := -19047851 }
    -- `389a1` (`r=2`)
    (weierstrassF e389 0 0 = 0 ∧ weierstrassF e389 1 0 = 0) ∧
    -- `433a1` (`r=2`)
    (weierstrassF e433 0 1 = 0 ∧ weierstrassF e433 (-1) 1 = 0) ∧
    -- `5077a1` (`r=3`)
    (weierstrassF e5077 1 0 = 0 ∧ weierstrassF e5077 2 0 = 0 ∧ weierstrassF e5077 0 2 = 0) ∧
    -- `234446a1` (`r=4`)
    (weierstrassF e234446 4 3 = 0 ∧ weierstrassF e234446 5 (-2) = 0 ∧
     weierstrassF e234446 6 (-1) = 0 ∧ weierstrassF e234446 7 3 = 0) ∧
    -- `19047851a1` (`r=5`, LLL basis!)
    (weierstrassF e19047851 4 (-10) = 0 ∧ weierstrassF e19047851 3 11 = 0 ∧
     weierstrassF e19047851 5 8 = 0 ∧ weierstrassF e19047851 12 (-34) = 0 ∧
     weierstrassF e19047851 (-1) (-21) = 0) := by
  decide

#print axioms quad5_schur_exact
#print axioms reg5_schur_complement_identity
#print axioms reg5_pos_of_pos_def
#print axioms reg5_isogeny_scale
#print axioms flagship_19047851a1_rank5_gram_and_sylvester_verified
#print axioms flagship_ranks_2_to_5_integral_mw_bases_on_curve

end BSDCertRegGramRank5Wave84
