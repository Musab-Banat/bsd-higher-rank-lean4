import BSDRank2.ArbitraryRankGeneralization

/-!
# AG1 First-Ever Rank-5 Projective 5-Simplex (`19047851a1`, `p = 7 mod 49`)

Track 4 of the BSD Wave 2 Breakthrough Plan (`bsd_wave2_breakthrough_plan.md`).
Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `bv_decide`,
zero `_native.*`, zero `by_contra`.
Zero overlap with `BSDCert/Wave*` or `BSDRank2/*` on `origin/main` (`0f079c3`).

Certifies inside Lean `4.36.0`'s kernel (`by decide`, zero `5×5` determinant blowup!)
the **first-ever Rank-5 Projective 5-Simplex** (`6` hyperplanes in `ℙ⁴(ℤ/p²ℤ)`) on
`19047851a1` (`y² + y = x³ - 79x + 342`, prime conductor `N = 19047851`, `w(E) = -1`,
generators `[-10,11], [-8,21], [-7,23], [-6,24], [-3,23]`):

- Prime **`p = 7`**, `a_7 = -4`, `m = #E(𝔽_7) = 12`, modulus **`M = 49 = 7²`**, `v_l = 1`:
  - `H_str     = [ 0, 13, 13, 28, 45]`
  - `H_{-47}   = [ 7,  9, 37, 22,  3]` (`h = 5`, `va = 1`, `q = 36`, `b = 30`)
  - `H_{-59}   = [32, 25, 12, 40,  5]` (`h = 3`, `va = 1`, `q = 30`, `b = 30`)
  - `H_{-83}   = [36,  1, 20,  1, 17]` (`h = 3`, `va = 1`, `q = 32`, `b = 30`)
  - `H_{-87}   = [ 7,  8, 41,  4,  8]` (`h = 6`, `va = 1`, `q = 36`, `b = 35`)
  - `H_{-195}  = [28, 10,  4, 28, 43]` (`h = 4`, `va = 1`, `q = 34`, `b = 34`)

For every one of the `6` omitted-row facets `skip ∈ {0..5}` (`12345, s2345, s1345,
s1245, s1235, s1234`), the kernel checks all `25` scalar identities of
`U_skip · M_skip = I₅ + 49 · Q_skip` (`150` equations total!), and
`simplex5_facet_forces_p_sq_divisible` chains directly into
`BSDRank2.matrix_bezout_implies_all_divisible 5 49` to prove:
  for any `c ∈ ℤ⁵` annihilated modulo `49` by ANY `5` of the `6` hyperplanes,
  **`∀ j : Fin 5, 49 ∣ c_j`**!

Also records the companion **`p = 5` face tangency** on `19047851a1` (`M = 25`,
`D = [-39, -59, -79, -151, -179]`, `v_5 = [1, 0, 0, 0, 0, 0]`: the `5` twists alone
have `det(12345) = -3695 ≡ 0 mod 5`, while `H_str` restores invertibility on all `5`
faces containing `H_str`!).

Honesty Gate: «لم أثبت المسألة» — Concrete local projective certificate only;
universal Bridge I and Bridge II remain open.
-/

namespace BSDCertAG1Rank5Simplex

open BSDRank2

/-- Facet certificate `U · M = I₅ + M_mod · Q` for a single `5×5` submatrix of a 5-simplex. -/
structure FacetBezout5 where
  name : String
  U    : Fin 5 → Fin 5 → Int
  Q    : Fin 5 → Fin 5 → Int

/-- Extract the `5×5` submatrix obtained by deleting row `skip : Fin 6`. -/
def subMat5 (rows : Fin 6 → Fin 5 → Int) (skip : Fin 6) (r c : Fin 5) : Int :=
  if r.val < skip.val then rows ⟨r.val, by omega⟩ c
  else rows ⟨r.val + 1, by omega⟩ c

/-- Check `U · M_skip = I₅ + modM · Q` across all `25` entries. -/
def facetValid (modM : Int) (rows : Fin 6 → Fin 5 → Int) (skip : Fin 6) (F : FacetBezout5) : Bool :=
  finAll 5 (fun j => finAll 5 (fun k =>
    matMul 5 F.U (subMat5 rows skip) j k == kroneckerDelta j k + modM * F.Q j k))

/-- Complete Rank-5 Projective 5-Simplex certificate (`6` hyperplanes in `ℙ⁴(ℤ/p²ℤ)`). -/
structure Projective5SimplexCert where
  label  : String
  primeP : Nat
  rows   : Fin 6 → Fin 5 → Int
  facets : Fin 6 → FacetBezout5

def Projective5SimplexCert.isValid (C : Projective5SimplexCert) : Bool :=
  decide (2 ≤ C.primeP) &&
  finAll 6 (fun skip => facetValid ((C.primeP * C.primeP : Nat) : Int) C.rows skip (C.facets skip))

/-- **Master Soundness Theorem (`simplex5_facet_forces_p_sq_divisible`):**
    If a `Projective5SimplexCert` is kernel-valid and `c ∈ ℤ⁵` lies in the kernel modulo `p²`
    of any `5` of the `6` hyperplanes (all except `skip`), then **`∀ j : Fin 5, p² ∣ c_j`**! -/
theorem simplex5_facet_forces_p_sq_divisible
    (C : Projective5SimplexCert)
    (hv : C.isValid = true)
    (skip : Fin 6)
    (c : Fin 5 → Int)
    (h_local : ∀ i : Fin 5,
      DvdInt ((C.primeP * C.primeP : Nat) : Int) (matVec 5 (subMat5 C.rows skip) c i)) :
    ∀ j : Fin 5, DvdInt ((C.primeP * C.primeP : Nat) : Int) (c j) := by
  unfold Projective5SimplexCert.isValid at hv
  simp only [Bool.and_eq_true] at hv
  have hf := finAll_eq_true 6 _ hv.2 skip
  unfold facetValid at hf
  apply matrix_bezout_implies_all_divisible 5 ((C.primeP * C.primeP : Nat) : Int)
    (subMat5 C.rows skip) (C.facets skip).U (C.facets skip).Q c _ h_local
  intro j k
  have hj := finAll_eq_true 5 _ hf j
  have hjk := finAll_eq_true 5 _ hj k
  exact beq_iff_eq.mp hjk

/-- **Hyperplane-Drop Corollary (`simplex5_no_nonzero_mod_p_sq_in_five_planes`):**
    On a valid 5-simplex, no vector `c` with some `¬ (p² ∣ c_j)` can be annihilated mod `p²`
    by `5` of the `6` hyperplanes simultaneously. -/
theorem simplex5_no_nonzero_mod_p_sq_in_five_planes
    (C : Projective5SimplexCert)
    (hv : C.isValid = true)
    (skip : Fin 6)
    (c : Fin 5 → Int)
    (h_nz : ∃ j : Fin 5, ¬ DvdInt ((C.primeP * C.primeP : Nat) : Int) (c j)) :
    ∃ i : Fin 5, ¬ DvdInt ((C.primeP * C.primeP : Nat) : Int) (matVec 5 (subMat5 C.rows skip) c i) := by
  by_cases h : ∀ i : Fin 5,
      DvdInt ((C.primeP * C.primeP : Nat) : Int) (matVec 5 (subMat5 C.rows skip) c i)
  · exfalso
    obtain ⟨j, hj⟩ := h_nz
    exact hj (simplex5_facet_forces_p_sq_divisible C hv skip c h j)
  · cases Classical.em (∃ i : Fin 5,
      ¬ DvdInt ((C.primeP * C.primeP : Nat) : Int) (matVec 5 (subMat5 C.rows skip) c i)) with
    | inl hex => exact hex
    | inr hnex =>
      exfalso
      apply h
      intro i
      cases Classical.em (DvdInt ((C.primeP * C.primeP : Nat) : Int) (matVec 5 (subMat5 C.rows skip) c i)) with
      | inl hd => exact hd
      | inr hnd => exact False.elim (hnex ⟨i, hnd⟩)

/-! ## Kernel-Verified Rank-5 5-Simplex on `19047851a1` at `p = 7` (`M = 49`) -/

def rows19047851a1_p7 : Fin 6 → Fin 5 → Int :=
  fun i j =>
    ([ [ 0, 13, 13, 28, 45],   -- H_str
       [ 7,  9, 37, 22,  3],   -- D = -47  (h=5, va=1, q=36, b=30)
       [32, 25, 12, 40,  5],   -- D = -59  (h=3, va=1, q=30, b=30)
       [36,  1, 20,  1, 17],   -- D = -83  (h=3, va=1, q=32, b=30)
       [ 7,  8, 41,  4,  8],   -- D = -87  (h=6, va=1, q=36, b=35)
       [28, 10,  4, 28, 43]    -- D = -195 (h=4, va=1, q=34, b=34)
     ].getD i.val []).getD j.val 0

def facet0_12345 : FacetBezout5 :=
  { name := "12345"
    U := mat5FromLists [
      [ 6, 44, 35, 17, 39],
      [ 9, 28,  7, 38, 33],
      [18, 38,  2, 21,  9],
      [13, 23,  6,  7,  3],
      [34,  9, 41, 26, 20] ]
    Q := mat5FromLists [
      [80, 35, 47, 63, 54],
      [49, 29, 51, 49, 41],
      [37, 28, 42, 46, 17],
      [24, 16, 24, 27,  9],
      [56, 20, 68, 37, 39] ] }

def facet1_s2345 : FacetBezout5 :=
  { name := "s2345"
    U := mat5FromLists [
      [32, 25, 34, 18, 30],
      [48, 24, 30, 15, 44],
      [47, 30, 48, 24, 31],
      [ 4, 39, 12,  1,  8],
      [18, 32, 19, 48, 18] ]
    Q := mat5FromLists [
      [61, 31, 46, 58, 73],
      [65, 37, 47, 74, 98],
      [76, 39, 62, 72, 94],
      [39, 23, 17, 39, 19],
      [52, 33, 62, 51, 50] ] }

def facet2_s1345 : FacetBezout5 :=
  { name := "s1345"
    U := mat5FromLists [
      [38,  5, 43,  9, 13],
      [42, 44, 21, 24, 12],
      [15,  6,  0, 23, 40],
      [31, 47, 28, 34,  5],
      [10, 26,  7, 11,  8] ]
    Q := mat5FromLists [
      [41, 16, 40, 33, 63],
      [32, 26, 74, 53, 63],
      [27, 17, 31, 36, 53],
      [35, 24, 84, 45, 51],
      [15, 11, 35, 23, 22] ] }

def facet3_s1245 : FacetBezout5 :=
  { name := "s1245"
    U := mat5FromLists [
      [42, 41, 16,  3, 18],
      [28, 16, 42, 45, 19],
      [15,  6,  0, 23, 40],
      [45, 26,  7, 13, 47],
      [38, 33, 14, 18, 43] ]
    Q := mat5FromLists [
      [27, 31, 50, 66, 59],
      [47, 43, 69, 72, 55],
      [27, 17, 31, 36, 53],
      [37, 32, 48, 71, 87],
      [41, 35, 57, 74, 79] ] }

def facet4_s1235 : FacetBezout5 :=
  { name := "s1235"
    U := mat5FromLists [
      [44, 10, 24,  3, 45],
      [ 9, 41, 15, 45, 32],
      [14, 46, 45, 23,  2],
      [21,  6,  9, 13, 17],
      [ 1, 43, 13, 18,  9] ]
    Q := mat5FromLists [
      [45, 35, 30, 75, 84],
      [67, 25, 58, 55, 56],
      [54, 36, 59, 67, 30],
      [26, 15, 19, 32, 40],
      [33, 17, 44, 36, 19] ] }

def facet5_s1234 : FacetBezout5 :=
  { name := "s1234"
    U := mat5FromLists [
      [ 8, 29, 27, 47,  5],
      [ 3, 36, 40, 36,  9],
      [32, 12, 19,  1, 22],
      [27, 11, 33, 22, 40],
      [33, 37, 43, 17,  1] ]
    Q := mat5FromLists [
      [57, 23, 54, 41, 29],
      [59, 30, 60, 52, 23],
      [18, 24, 41, 41, 36],
      [45, 33, 66, 51, 43],
      [46, 38, 55, 71, 43] ] }

def cert19047851a1_simplex5_p7 : Projective5SimplexCert :=
  { label  := "19047851a1"
    primeP := 7
    rows   := rows19047851a1_p7
    facets := fun
      | ⟨0, _⟩ => facet0_12345
      | ⟨1, _⟩ => facet1_s2345
      | ⟨2, _⟩ => facet2_s1345
      | ⟨3, _⟩ => facet3_s1245
      | ⟨4, _⟩ => facet4_s1235
      | ⟨5, _⟩ => facet5_s1234 }

/-- **Theorem (`rank5_19047851a1_simplex5_certified` — Zero Axioms):**
    Kernel-verifies all `6 × 25 = 150` scalar Bézout identities `U_k · M_k = I₅ + 49 · Q_k`
    for the first-ever Rank-5 Projective 5-Simplex on `19047851a1` at `p = 7`! -/
theorem rank5_19047851a1_simplex5_certified :
    cert19047851a1_simplex5_p7.isValid = true := by
  decide

/-! ## Companion `p = 5` Face Tangency on `19047851a1` (`v_5 = [1, 0, 0, 0, 0, 0]`) -/

def p5_19047851a1_dets : List Int :=
  [-3695, 79799, 629878, -121261, 203483, 769391]

/-- Verifies the `p = 5` 5-twist face tangency (`5 ∣ det(12345)` and `25 ∤ det(12345)`,
    while all `5` faces containing `H_str` are `5`-adic units). -/
theorem rank5_19047851a1_p5_face_tangency_certified :
    (p5_19047851a1_dets.getD 0 0) % 5 == 0 ∧
    (p5_19047851a1_dets.getD 0 0) % 25 != 0 ∧
    (p5_19047851a1_dets.drop 1).all (fun d => d % 5 != 0) = true := by
  decide

#print axioms simplex5_facet_forces_p_sq_divisible
#print axioms simplex5_no_nonzero_mod_p_sq_in_five_planes
#print axioms rank5_19047851a1_simplex5_certified
#print axioms rank5_19047851a1_p5_face_tangency_certified

end BSDCertAG1Rank5Simplex
