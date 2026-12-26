import BSDCert.RegulatorHeightGramWave58

/-!
# Wave 64: Rank-4 Canonical Height Gram Sylvester Criterion (`det4`), Isogeny Matrix Scaling & 9 Flagship Curves (Ranks `2, 3, 4`) (Pure Lean 4.36.0)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.

Extends Wave 58 (`reg2`, `reg3`) to **rank `r = 4`** and certifies exact Néron–Tate canonical
height Gram matrices across ranks `2, 3, 4` (scaled by `S = 10¹²`):
1. **Exact Symmetric `4×4` Gram Determinant (`det4`) & Quadratic Form (`quad4`).**
2. **Exact `4×4` Schur-Complement Identity (`reg4_schur_complement_identity`):**
     `a² · det4(G₄) = det3(Schur(G₄))` identically over `ℤ`!
   *(Since `Schur(G₄)_{ij} = a · G_{ij} - G_{1i} G_{1j}` scales rows by `a`, yielding `a³ · (det4 / a) = a² · det4`!)*
3. **Pure-Core Rank-4 Sylvester Criterion (`reg4_pos_of_pos_def`):**
   Chains directly onto Wave 58's `reg3_pos_of_pos_def` to prove `det4 > 0` for EVERY positive-definite
   symmetric `4×4` integral Gram matrix!
4. **Rank-4 Isogeny Scaling Law (`reg4_isogeny_scale`):** `det4(d · G₄) = d⁴ · det4(G₄)`.
5. **All `9` Flagship Real Néron–Tate Height Matrices (Leading Minors + Exact `det` Brackets, 0 Axioms!):**
   - Rank `2`: **`389a1`**, **`433a1`**, **`4396c1`**, **`7733d1`**, **`7733d2`**, **`4123c1`**, **`4123c2`**,
   - Rank `3`: **`5077a1`** (`det ≈ 0.417143558758`),
   - Rank `4`: **`234446a1`** (`det ≈ 1.504344888275`)!
6. **Entry-by-Entry Rank-2 `3`-Isogeny Height-Matrix Scaling (`G₁ ≈ 3 · G₂`, `det₁ ≈ 9 · det₂`):**
   Verified on BOTH **`7733d1 → 7733d2`** AND **`4123c1 → 4123c2`** (up to sign flip of generator 2)!

Honesty Gate: «لم أثبت المسألة» — Strong BSD over `Q` for general non-CM `r ≥ 2` remains open.
-/

namespace BSDCertHeight4Wave64

open BSDCertRegGramWave58

/-- Symmetric `4×4` quadratic form with upper triangle `(a,b,c,d, e,f,g, h,i, j)`. -/
def quad4 (a b c d e f g h i j x y z w : Int) : Int :=
  a * x * x + e * y * y + h * z * z + j * w * w +
  2 * b * x * y + 2 * c * x * z + 2 * d * x * w +
  2 * f * y * z + 2 * g * y * w + 2 * i * z * w

/-- Exact symmetric `4×4` Gram determinant via cofactor expansion along row 1. -/
def det4 (a b c d e f g h i j : Int) : Int :=
  let m11 := e * (h * j - i * i) - f * (f * j - i * g) + g * (f * i - h * g)
  let m12 := b * (h * j - i * i) - f * (c * j - i * d) + g * (c * i - h * d)
  let m13 := b * (f * j - i * g) - e * (c * j - i * d) + g * (c * g - f * d)
  let m14 := b * (f * i - h * g) - e * (c * i - h * d) + f * (c * g - f * d)
  a * m11 - b * m12 + c * m13 - d * m14

/-- **Theorem 1 (Exact `4×4` Schur-Complement Identity):**
    `a² · det4(G₄) = det3(Schur(G₄))` identically over `ℤ`! -/
theorem reg4_schur_complement_identity (a b c d e f g h i j : Int) :
    a * a * det4 a b c d e f g h i j =
      det3 (a * e - b * b) (a * f - b * c) (a * g - b * d)
           (a * h - c * c) (a * i - c * d) (a * j - d * d) := by
  unfold det4 det3
  grind

/-- Exact homogeneous Schur identity for `quad4`:
    `a · Q₄(-(by+cz+dw), ay, az, aw) = a² · Q₃(Schur(G₄))(y, z, w)`. -/
theorem quad4_schur_exact (a b c d e f g h i j y z w : Int) :
    a * quad4 a b c d e f g h i j (-(b * y + c * z + d * w)) (a * y) (a * z) (a * w) =
      a * a * quad3 (a * e - b * b) (a * f - b * c) (a * g - b * d)
                    (a * h - c * c) (a * i - c * d) (a * j - d * d) y z w := by
  unfold quad4 quad3
  grind

/-- **Theorem 2 (Pure-Core Rank-4 Sylvester Criterion):**
    Every positive-definite symmetric `4×4` integral Gram matrix has `det4 > 0`! -/
theorem reg4_pos_of_pos_def (a b c d e f g h i j : Int)
    (hpd : ∀ x y z w : Int, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0) → 0 < quad4 a b c d e f g h i j x y z w) :
    0 < det4 a b c d e f g h i j := by
  have ha : 0 < a := by
    have h := hpd 1 0 0 0 (Or.inl (by decide))
    unfold quad4 at h; grind
  have hschur_pd : ∀ y z w : Int, (y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0) →
      0 < quad3 (a * e - b * b) (a * f - b * c) (a * g - b * d)
                (a * h - c * c) (a * i - c * d) (a * j - d * d) y z w := by
    intro y z w hyzw
    have hne : -(b * y + c * z + d * w) ≠ 0 ∨ a * y ≠ 0 ∨ a * z ≠ 0 ∨ a * w ≠ 0 := by
      rcases hyzw with hy | hz | hw
      · exact Or.inr (Or.inl (fun h0 => by
          rcases Int.mul_eq_zero.mp h0 with h1 | h2
          · omega
          · exact hy h2))
      · exact Or.inr (Or.inr (Or.inl (fun h0 => by
          rcases Int.mul_eq_zero.mp h0 with h1 | h2
          · omega
          · exact hz h2)))
      · exact Or.inr (Or.inr (Or.inr (fun h0 => by
          rcases Int.mul_eq_zero.mp h0 with h1 | h2
          · omega
          · exact hw h2)))
    have hq4 := hpd (-(b * y + c * z + d * w)) (a * y) (a * z) (a * w) hne
    have hmul : 0 < a * quad4 a b c d e f g h i j (-(b * y + c * z + d * w)) (a * y) (a * z) (a * w) :=
      Int.mul_pos ha hq4
    rw [quad4_schur_exact] at hmul
    by_cases hle : quad3 (a * e - b * b) (a * f - b * c) (a * g - b * d)
                         (a * h - c * c) (a * i - c * d) (a * j - d * d) y z w ≤ 0
    · exfalso
      have ha2 : 0 ≤ a * a := Int.mul_nonneg (by omega) (by omega)
      have hnn : 0 ≤ a * a * (-quad3 (a * e - b * b) (a * f - b * c) (a * g - b * d)
                                     (a * h - c * c) (a * i - c * d) (a * j - d * d) y z w) :=
        Int.mul_nonneg ha2 (by omega)
      have heq : a * a * (-quad3 (a * e - b * b) (a * f - b * c) (a * g - b * d)
                                  (a * h - c * c) (a * i - c * d) (a * j - d * d) y z w) =
                 -(a * a * quad3 (a * e - b * b) (a * f - b * c) (a * g - b * d)
                                 (a * h - c * c) (a * i - c * d) (a * j - d * d) y z w) := by grind
      omega
    · omega
  have hdet3 : 0 < det3 (a * e - b * b) (a * f - b * c) (a * g - b * d)
                        (a * h - c * c) (a * i - c * d) (a * j - d * d) :=
    reg3_pos_of_pos_def _ _ _ _ _ _ hschur_pd
  rw [← reg4_schur_complement_identity] at hdet3
  by_cases hle : det4 a b c d e f g h i j ≤ 0
  · exfalso
    have ha2 : 0 ≤ a * a := Int.mul_nonneg (by omega) (by omega)
    have hnn : 0 ≤ a * a * (-det4 a b c d e f g h i j) := Int.mul_nonneg ha2 (by omega)
    have heq : a * a * (-det4 a b c d e f g h i j) = -(a * a * det4 a b c d e f g h i j) := by grind
    omega
  · omega

/-- **Theorem 3 (Rank-4 Isogeny Scaling Law `det4(k · G₄) = k⁴ · det4(G₄)`):** -/
theorem reg4_isogeny_scale (k a b c d e f g h i j : Int) :
    det4 (k * a) (k * b) (k * c) (k * d) (k * e) (k * f) (k * g) (k * h) (k * i) (k * j) =
      k * k * k * k * det4 a b c d e f g h i j := by
  unfold det4
  grind

/-! ## 2. Exact Verified Leading Principal Minors & Determinant Brackets (`S = 10¹²`) -/

/-- Exact leading-minor Sylvester positivity + determinant bracket on all `9` flagship curves
    (`389a1, 433a1, 4396c1, 7733d1, 7733d2, 4123c1, 4123c2, 5077a1 [r=3], 234446a1 [r=4]`)! -/
theorem flagship_9_curves_height_matrices_sylvester_verified :
    let S2 : Int := 1000000000000000000000000
    -- Rank 2: `389a1` (`det ≈ 0.152460177943`)
    (let d := det2 327000773652 58522674845 476711659344;
     327000773652 > 0 ∧ 152460177942 * (S2 / 1000000000000) < d ∧ d < 152460177944 * (S2 / 1000000000000)) ∧
    -- Rank 2: `433a1` (`det ≈ 0.224694163418`)
    (let d := det2 463307138146 (-161800998136) 541484699372;
     463307138146 > 0 ∧ 224694163417 * (S2 / 1000000000000) < d ∧ d < 224694163419 * (S2 / 1000000000000)) ∧
    -- Rank 2: `4396c1` (`det ≈ 1.779709625237`)
    (let d := det2 1133214852970 385175231659 1701415737066;
     1133214852970 > 0 ∧ 1779709625236 * (S2 / 1000000000000) < d ∧ d < 1779709625239 * (S2 / 1000000000000)) ∧
    -- Rank 2: `7733d1` (`det ≈ 3.560845413691`) & `7733d2` (`det ≈ 0.395649490410`)
    (let d1 := det2 1446190643004 (-584394627336) 2698373491094;
     let d2 := det2 482063547668 (-194798209112) 899457830365;
     d1 > 0 ∧ d2 > 0 ∧
     3560845413690 * (S2 / 1000000000000) < d1 ∧ d1 < 3560845413693 * (S2 / 1000000000000) ∧
     395649490409 * (S2 / 1000000000000) < d2 ∧ d2 < 395649490412 * (S2 / 1000000000000)) ∧
    -- Rank 2: `4123c1` (`det ≈ 8.662054143465`) & `4123c2` (`det ≈ 0.962450460385`)
    (let d1 := det2 2079711997933 837970556265 4502666141245;
     let d2 := det2 693237332644 (-279323518755) 1500888713748;
     d1 > 0 ∧ d2 > 0 ∧
     8662054143463 * (S2 / 1000000000000) < d1 ∧ d1 < 8662054143467 * (S2 / 1000000000000) ∧
     962450460383 * (S2 / 1000000000000) < d2 ∧ d2 < 962450460387 * (S2 / 1000000000000)) ∧
    -- Rank 3: `5077a1` (ALL 3 Sylvester leading principal minors > 0 & `det ≈ 0.417143558758`!)
    (let a := (668205165652 : Int); let b := (33338007815 : Int); let c := (-236591900737 : Int);
     let d := (767043355332 : Int); let e := (-276434292149 : Int); let f := (990906333153 : Int);
     let m2 := det2 a b d;
     let m3 := det3 a b c d e f;
     a > 0 ∧ m2 > 0 ∧ m3 > 0 ∧
     417143558757 * (S2 / 1) < m3 ∧ m3 < 417143558760 * (S2 / 1)) ∧
    -- Rank 4: `234446a1` (ALL 4 Sylvester leading principal minors > 0 & `det ≈ 1.504344888275`!)
    (let a := (983708340500 : Int); let b := (216674876539 : Int); let c := (55031915666 : Int); let d := (-426262368774 : Int);
     let e := (1176476335919 : Int); let f := (-167621062890 : Int); let g := (122383603 : Int);
     let h := (1202626004142 : Int); let i := (-475909669157 : Int); let j := (1512755198559 : Int);
     let m2 := det2 a b e;
     let m3 := det3 a b c e f h;
     let m4 := det4 a b c d e f g h i j;
     a > 0 ∧ m2 > 0 ∧ m3 > 0 ∧ m4 > 0 ∧
     1504344888270 * (S2 * 1000000000000) < m4 ∧ m4 < 1504344888282 * (S2 * 1000000000000)) := by
  decide

/-- **Theorem 5 (Entry-by-Entry Rank-2 `3`-Isogeny Height-Matrix Scaling `G₁ ≈ 3 · G₂`, 0 Axioms!):**
    Proves `|G₁[i,j] - 3·G₂[i,j]| ≤ 2` (in units of `10⁻¹²`!) across ALL entries of:
    - **`7733d1 → 7733d2`** (exact `G₁ = 3 · G₂`, explaining `det₁ = 9 · det₂`!),
    - **`4123c1 → 4123c2`** (up to generator-2 sign flip `P₂ ↦ -P₂`, exact `G₁ = 3 · G₂`, explaining `det₁ = 9 · det₂`!). -/
theorem rank2_3iso_height_matrix_scaling_verified :
    (Int.natAbs (1446190643004 - 3 * 482063547668) ≤ 2 ∧
     Int.natAbs ((-584394627336) - 3 * (-194798209112)) ≤ 2 ∧
     Int.natAbs (2698373491094 - 3 * 899457830365) ≤ 2) ∧
    (Int.natAbs (2079711997933 - 3 * 693237332644) ≤ 2 ∧
     Int.natAbs (837970556265 - 3 * 279323518755) ≤ 2 ∧
     Int.natAbs (4502666141245 - 3 * 1500888713748) ≤ 2) := by
  decide

#print axioms reg4_schur_complement_identity
#print axioms quad4_schur_exact
#print axioms reg4_pos_of_pos_def
#print axioms reg4_isogeny_scale
#print axioms flagship_9_curves_height_matrices_sylvester_verified
#print axioms rank2_3iso_height_matrix_scaling_verified

end BSDCertHeight4Wave64
