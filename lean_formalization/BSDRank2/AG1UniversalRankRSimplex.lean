import BSDRank2.ArbitraryRankGeneralization

/-!
# AG1 Universal Rank-`r` Projective `r`-Simplex Framework (`ProjectiveSimplexCert r`)

Track 3 of the BSD Wave 6 Breakthrough Plan (`ag1/bsd-wave6-breakthroughs`).
Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `bv_decide`,
zero `_native.*`, zero `by_contra`.
Zero overlap with `BSDCert/Wave*` or `BSDRank2/*` on `origin/main` (`db06875`).

Unifies our separate Rank-2 (`ProjectiveTriangleCert`), Rank-3 (`ProjectiveTetrahedronCert`),
Rank-4 (`Simplex4Cert`), Rank-5 (`Simplex5Cert`), and Rank-6 (`Facet6`) constructions into
**ONE completely general, arbitrary-rank `r` theorem** over pure Lean `4.36.0` Core:

- `ProjectiveSimplexCert r`: holds `r + 1` hyperplanes in `ℙ^{r-1}(ℤ/p²ℤ)` plus all `r + 1`
  omitted-row facet Bézout inverses `U_skip · M_skip = I_r + p² · Q_skip`.
- **`universal_simplex_facet_divisible`:** For ANY `r : Nat`, ANY kernel-valid
  `ProjectiveSimplexCert r`, and ANY `skip : Fin (r + 1)`, if `c ∈ ℤ^r` lies in the mod-`p²`
  kernel of the `r` hyperplanes omitting `skip`, then **`∀ j : Fin r, p² ∣ c_j`**!
- **`universal_simplex_kills_hyperplane_drop`:** No vector `c ∈ ℤ^r` with some `¬ (p² ∣ c_j)`
  can be annihilated modulo `p²` by ANY `r` of the `r + 1` hyperplanes!
- **`universal_simplex_forces_rank_r_separation`:** If `L_str` (row `0`) and any `r - 1`
  of the `r` anticyclotomic hyperplanes annihilate `c` modulo `p²`, then `p² ∣ c_j` for all `j`!

Honesty Gate: «لم أثبت المسألة» — Structural linear-algebra engine over `ℤ/p²ℤ` only;
universal Bridge I and Bridge II remain open.
-/

namespace BSDCertAG1UniversalSimplex

open BSDRank2

/-- Generic `r × r` matrix extracted from a nested `List (List Int)`. -/
def matFromLists (r : Nat) (rows : List (List Int)) (i j : Fin r) : Int :=
  (rows.getD i.val []).getD j.val 0

/-- Single omitted-row `r × r` facet Bézout certificate `U · M_skip = I_r + p² · Q`. -/
structure SimplexFacet (r : Nat) where
  U : Fin r → Fin r → Int
  Q : Fin r → Fin r → Int

/-- Delete row `skip : Fin (r + 1)` from an `(r + 1) × r` hyperplane matrix. -/
def subMat (r : Nat) (rows : Fin (r + 1) → Fin r → Int) (skip : Fin (r + 1)) (i j : Fin r) : Int :=
  if i.val < skip.val then rows ⟨i.val, by omega⟩ j
  else rows ⟨i.val + 1, by omega⟩ j

/-- Boolean checker verifying all `r²` entries of `U · M_skip = I_r + modM · Q`. -/
def facetValid (r : Nat) (modM : Int) (rows : Fin (r + 1) → Fin r → Int)
    (skip : Fin (r + 1)) (F : SimplexFacet r) : Bool :=
  finAll r (fun j => finAll r (fun k =>
    matMul r F.U (subMat r rows skip) j k == kroneckerDelta j k + modM * F.Q j k))

/-- Universal arbitrary-rank Projective `r`-Simplex certificate (`r + 1` hyperplanes in `ℙ^{r-1}(ℤ/p²ℤ)`). -/
structure ProjectiveSimplexCert (r : Nat) where
  label  : String
  primeP : Nat
  rows   : Fin (r + 1) → Fin r → Int
  facets : Fin (r + 1) → SimplexFacet r

def ProjectiveSimplexCert.modSq {r : Nat} (C : ProjectiveSimplexCert r) : Int :=
  ((C.primeP * C.primeP : Nat) : Int)

def ProjectiveSimplexCert.isValid {r : Nat} (C : ProjectiveSimplexCert r) : Bool :=
  decide (2 ≤ C.primeP) &&
  finAll (r + 1) (fun skip => facetValid r C.modSq C.rows skip (C.facets skip))

/-- **Theorem (`universal_simplex_facet_divisible`):**
    For ALL ranks `r : Nat` and ALL omitted rows `skip : Fin (r + 1)`, annihilating the `r`
    remaining hyperplanes mod `p²` forces `p² ∣ c_j` for every coordinate `j : Fin r`! -/
theorem universal_simplex_facet_divisible {r : Nat} (C : ProjectiveSimplexCert r)
    (hv : C.isValid = true) (skip : Fin (r + 1)) (c : Fin r → Int)
    (h_local : ∀ i : Fin r, DvdInt C.modSq (matVec r (subMat r C.rows skip) c i)) :
    ∀ j : Fin r, DvdInt C.modSq (c j) := by
  unfold ProjectiveSimplexCert.isValid at hv
  simp only [Bool.and_eq_true] at hv
  have hf := finAll_eq_true (r + 1) _ hv.2 skip
  unfold facetValid at hf
  apply matrix_bezout_implies_all_divisible r C.modSq
    (subMat r C.rows skip) (C.facets skip).U (C.facets skip).Q c _ h_local
  intro j k
  exact beq_iff_eq.mp (finAll_eq_true r _ (finAll_eq_true r _ hf j) k)

/-- **Corollary (`universal_simplex_kills_hyperplane_drop`):**
    Any vector `c ∈ ℤ^r` with at least one coordinate not divisible by `p²` must fail to vanish
    modulo `p²` on at least one hyperplane of every `r`-subset of the `(r + 1)` hyperplanes! -/
theorem universal_simplex_kills_hyperplane_drop {r : Nat} (C : ProjectiveSimplexCert r)
    (hv : C.isValid = true) (skip : Fin (r + 1)) (c : Fin r → Int)
    (h_nz : ∃ j : Fin r, ¬ DvdInt C.modSq (c j)) :
    ∃ i : Fin r, ¬ DvdInt C.modSq (matVec r (subMat r C.rows skip) c i) := by
  cases Classical.em (∃ i : Fin r, ¬ DvdInt C.modSq (matVec r (subMat r C.rows skip) c i)) with
  | inl hex => exact hex
  | inr hnex =>
    exfalso
    have hall : ∀ i : Fin r, DvdInt C.modSq (matVec r (subMat r C.rows skip) c i) := by
      intro i
      cases Classical.em (DvdInt C.modSq (matVec r (subMat r C.rows skip) c i)) with
      | inl hd => exact hd
      | inr hnd => exact False.elim (hnex ⟨i, hnd⟩)
    obtain ⟨j, hj⟩ := h_nz
    exact hj (universal_simplex_facet_divisible C hv skip c hall j)

/-- **Corollary (`universal_simplex_strict_plus_shadows_separates`):**
    Dropping any single anticyclotomic twist `k : Fin r` (keeping `L_str` at row `0` plus the
    remaining `r - 1` shadows) still strictly forces `∀ j : Fin r, p² ∣ c_j`! -/
theorem universal_simplex_strict_plus_shadows_separates {r : Nat} (C : ProjectiveSimplexCert r)
    (hv : C.isValid = true) (dropTwist : Fin r) (c : Fin r → Int)
    (h_local : ∀ i : Fin r,
      DvdInt C.modSq (matVec r (subMat r C.rows ⟨dropTwist.val + 1, by omega⟩) c i)) :
    ∀ j : Fin r, DvdInt C.modSq (c j) :=
  universal_simplex_facet_divisible C hv ⟨dropTwist.val + 1, by omega⟩ c h_local

/-- **Minimal Universal Instantiation (`Rank 2` `194766c4`, `#Sha = 4`, `p = 5 mod 25`):**
    Confirms the single universal `ProjectiveSimplexCert r` API works identically for `r = 2`! -/
def cert_r2_194766c4_p5 : ProjectiveSimplexCert 2 :=
  { label  := "194766c4 (#Sha=4, universal r=2)"
    primeP := 5
    rows   := fun i j => ([ [21, 23], [18, 23], [17, 20] ].getD i.val []).getD j.val 0
    facets := fun
      -- skip 0 (rows 1,2): M = [[18,23],[17,20]], det = -31 ≡ 19 (mod 25), det⁻¹ ≡ 4
      | ⟨0, _⟩ => { U := matFromLists 2 [[5, 8], [7, 22]], Q := matFromLists 2 [[9, 11], [20, 24]] }
      -- skip 1 (rows 0,2): M = [[21,23],[17,20]], det = 29 ≡ 4 (mod 25), det⁻¹ ≡ 19
      | ⟨1, _⟩ => { U := matFromLists 2 [[5, 13], [2, 24]], Q := matFromLists 2 [[13, 15], [18, 21]] }
      -- skip 2 (rows 0,1): M = [[21,23],[18,23]], det = 69 ≡ 19 (mod 25), det⁻¹ ≡ 4
      | ⟨2, _⟩ => { U := matFromLists 2 [[17, 8], [3, 9]], Q := matFromLists 2 [[20, 23], [9, 11]] } }

-- Check exact U*M = I + 25*Q in kernel!
theorem universal_r2_194766c4_certified : cert_r2_194766c4_p5.isValid = true := by
  decide

#print axioms universal_simplex_facet_divisible
#print axioms universal_simplex_kills_hyperplane_drop
#print axioms universal_simplex_strict_plus_shadows_separates
#print axioms universal_r2_194766c4_certified

end BSDCertAG1UniversalSimplex
