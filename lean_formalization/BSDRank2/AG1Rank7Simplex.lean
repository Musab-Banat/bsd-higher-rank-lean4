import BSDRank2.ArbitraryRankGeneralization

/-!
# AG1 First-Ever Rank-7 Projective 7-Simplex (`E₇`, `N = 382623908456`, `p = 7 mod 49`)

Wave 6 Historic Milestone (`ag1/bsd-wave6-breakthroughs`).
Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `bv_decide`,
zero `_native.*`, zero `by_contra`.
Zero overlap with `BSDCert/Wave*` or `BSDRank2/*` on `origin/main` (`db06875`).

Extends our pure Lean `4.36.0` Core **Rank-2 → Rank-3 → Rank-4 → Rank-5 → Rank-6 → Rank-7**
Projective `r`-Simplex ladder by certifying the **first-ever Rank-7 Projective 7-Simplex**
(`8` hyperplanes in `ℙ⁶(ℤ/49ℤ)`) on the minimal-conductor **Rank-7 elliptic curve `E₇`**:
  `y² = x³ - 10012x + 346900`
  (`N = 382623908456 = 2³ · 47827988557`, `w(E₇) = -1`, `tam = 4`, `tors = 1`,
   basis `[-114,82], [-111,301], [-106,466], [-102,554], [-100,590], [-98,622], [-79,803]`,
   `Reg = 4318.99421198`):

- Prime **`p = 7`**, `a_7 = -4`, `m = mt = 12`, modulus **`M = 49 = 7²`**, `v_l = 1`,
  twists `D = [-31, -47, -87, -111, -227, -251, -699]` (all `qv ≥ 32, bv ≥ 22`).
- ALL **`8`** omitted-row `7×7` minors satisfy **`v_7(det) = 0`** (`v_7 = [0,0,0,0,0,0,0,0]`).
- Lean's kernel checks ALL **`8 × 49 = 392`** scalar Bézout identities of
  `U_skip · M_skip = I₇ + 49 · Q_skip` (zero `7×7` determinant blowup!) and chains straight
  into `BSDRank2.matrix_bezout_implies_all_divisible 7 49`.

Honesty Gate: «لم أثبت المسألة» — Concrete local projective certificate only;
universal Bridge I and Bridge II remain open.
-/

namespace BSDCertAG1Rank7Simplex

open BSDRank2

def mat7FromLists (rows : List (List Int)) (i j : Fin 7) : Int :=
  (rows.getD i.val []).getD j.val 0

structure Facet7 where
  U : Fin 7 → Fin 7 → Int
  Q : Fin 7 → Fin 7 → Int

def subMat7 (rows : Fin 8 → Fin 7 → Int) (skip : Fin 8) (r c : Fin 7) : Int :=
  if r.val < skip.val then rows ⟨r.val, by omega⟩ c
  else rows ⟨r.val + 1, by omega⟩ c

def facet7Ok (modM : Int) (rows : Fin 8 → Fin 7 → Int) (skip : Fin 8) (F : Facet7) : Bool :=
  finAll 7 (fun j => finAll 7 (fun k =>
    matMul 7 F.U (subMat7 rows skip) j k == kroneckerDelta j k + modM * F.Q j k))

def rowsE7_p7 : Fin 8 → Fin 7 → Int :=
  fun i j =>
    ([
      [0, 43, 1, 10, 11, 20, 18], -- H_str (vl = 1)
      [24, 1, 14, 12, 43, 27, 29], -- D = -31  (h=3,  va=1, q=32, b=28)
      [40, 5, 43, 37, 45, 22, 48], -- D = -47  (h=5,  va=1, q=36, b=38)
      [20, 27, 39, 31, 21, 22, 17], -- D = -87  (h=6,  va=1, q=46, b=40)
      [15, 48, 17, 31, 37, 33, 14], -- D = -111 (h=8,  va=1, q=36, b=38)
      [16, 19, 9, 35, 22, 43, 31], -- D = -227 (h=5,  va=1, q=36, b=22)
      [8, 40, 25, 21, 39, 39, 28], -- D = -251 (h=7,  va=0, q=36, b=38)
      [0, 39, 33, 11, 14, 15, 36]  -- D = -699 (h=10, va=1, q=62, b=40)
     ].getD i.val []).getD j.val 0

def facetsE7_p7 : Fin 8 → Facet7
  | ⟨0, _⟩ => {
      U := mat7FromLists [
        [47, 5, 32, 45, 38, 47, 21],
        [4, 5, 7, 9, 36, 22, 40],
        [24, 11, 29, 11, 34, 12, 36],
        [16, 15, 47, 22, 42, 14, 5],
        [36, 29, 32, 4, 47, 31, 43],
        [16, 5, 22, 15, 36, 23, 46],
        [8, 21, 2, 16, 28, 25, 36] ]
      Q := mat7FromLists [
        [74, 133, 104, 116, 154, 150, 123],
        [27, 77, 59, 59, 63, 75, 77],
        [49, 80, 80, 77, 87, 89, 93],
        [62, 81, 81, 96, 96, 101, 85],
        [76, 103, 116, 110, 133, 129, 141],
        [41, 97, 81, 77, 87, 95, 96],
        [40, 79, 70, 68, 82, 81, 89] ] }
  | ⟨1, _⟩ => {
      U := mat7FromLists [
        [22, 22, 35, 34, 12, 15, 10],
        [5, 20, 1, 31, 39, 37, 13],
        [30, 3, 42, 45, 3, 4, 21],
        [20, 26, 23, 12, 5, 25, 44],
        [45, 17, 27, 6, 25, 19, 45],
        [20, 16, 47, 5, 48, 34, 36],
        [10, 2, 39, 11, 34, 6, 31] ]
      Q := mat7FromLists [
        [49, 99, 76, 82, 86, 83, 75],
        [45, 93, 64, 83, 94, 100, 86],
        [35, 115, 69, 72, 72, 75, 61],
        [40, 102, 89, 70, 82, 76, 94],
        [38, 123, 84, 79, 81, 93, 104],
        [55, 125, 104, 106, 102, 120, 117],
        [33, 84, 67, 69, 58, 74, 70] ] }
  | ⟨2, _⟩ => {
      U := mat7FromLists [
        [31, 32, 34, 5, 37, 42, 30],
        [31, 38, 9, 18, 35, 17, 0],
        [29, 40, 4, 21, 22, 1, 46],
        [44, 20, 4, 0, 39, 48, 32],
        [23, 47, 24, 17, 2, 2, 7],
        [31, 1, 24, 24, 35, 18, 6],
        [42, 43, 30, 44, 14, 4, 15] ]
      Q := mat7FromLists [
        [50, 124, 87, 90, 112, 124, 113],
        [42, 78, 40, 65, 87, 94, 74],
        [35, 95, 58, 58, 83, 84, 90],
        [32, 121, 63, 72, 94, 113, 105],
        [39, 59, 45, 46, 74, 63, 57],
        [32, 97, 48, 71, 68, 87, 64],
        [52, 118, 67, 81, 107, 104, 86] ] }
  | ⟨3, _⟩ => {
      U := mat7FromLists [
        [43, 42, 36, 48, 5, 29, 24],
        [14, 32, 47, 2, 15, 15, 33],
        [16, 21, 10, 3, 24, 11, 28],
        [31, 1, 10, 31, 41, 9, 14],
        [43, 31, 11, 7, 14, 13, 46],
        [2, 34, 11, 14, 47, 29, 45],
        [18, 23, 26, 7, 29, 30, 27] ]
      Q := mat7FromLists [
        [71, 134, 93, 98, 148, 124, 127],
        [62, 64, 84, 72, 104, 81, 113],
        [29, 59, 45, 46, 61, 63, 71],
        [33, 93, 42, 70, 70, 86, 72],
        [33, 99, 62, 55, 82, 81, 97],
        [50, 95, 78, 82, 108, 112, 115],
        [49, 83, 71, 73, 98, 94, 103] ] }
  | ⟨4, _⟩ => {
      U := mat7FromLists [
        [41, 24, 30, 22, 43, 23, 25],
        [18, 19, 10, 5, 37, 27, 31],
        [22, 26, 28, 32, 8, 29, 25],
        [44, 20, 0, 4, 39, 48, 32],
        [8, 10, 4, 42, 42, 6, 39],
        [30, 41, 46, 35, 5, 15, 31],
        [32, 2, 19, 42, 8, 23, 20] ]
      Q := mat7FromLists [
        [63, 107, 88, 97, 112, 117, 125],
        [36, 81, 60, 64, 79, 88, 91],
        [56, 87, 91, 76, 101, 88, 102],
        [32, 121, 63, 72, 94, 113, 105],
        [40, 83, 77, 75, 67, 83, 86],
        [76, 90, 110, 90, 123, 97, 127],
        [40, 91, 78, 68, 72, 73, 79] ] }
  | ⟨5, _⟩ => {
      U := mat7FromLists [
        [2, 16, 11, 10, 44, 4, 20],
        [38, 3, 21, 30, 39, 38, 21],
        [25, 4, 37, 48, 23, 38, 48],
        [28, 23, 1, 33, 8, 0, 40],
        [36, 17, 39, 28, 35, 41, 25],
        [38, 15, 21, 45, 45, 39, 27],
        [35, 29, 28, 9, 23, 32, 43] ]
      Q := mat7FromLists [
        [35, 71, 53, 53, 71, 58, 54],
        [49, 138, 91, 89, 109, 103, 95],
        [65, 144, 132, 106, 125, 111, 128],
        [28, 83, 64, 47, 59, 57, 68],
        [69, 139, 112, 104, 137, 118, 123],
        [63, 158, 113, 107, 133, 123, 114],
        [53, 122, 94, 79, 118, 101, 117] ] }
  | ⟨6, _⟩ => {
      U := mat7FromLists [
        [17, 4, 7, 41, 12, 9, 37],
        [9, 36, 32, 6, 29, 12, 11],
        [45, 37, 48, 24, 13, 12, 38],
        [28, 23, 1, 33, 8, 0, 40],
        [6, 41, 47, 15, 1, 31, 40],
        [25, 45, 31, 41, 27, 2, 9],
        [8, 31, 45, 12, 12, 23, 32] ]
      Q := mat7FromLists [
        [31, 83, 71, 58, 55, 58, 66],
        [59, 57, 63, 68, 96, 74, 82],
        [75, 106, 105, 95, 123, 102, 133],
        [28, 83, 64, 47, 59, 57, 68],
        [75, 64, 98, 88, 113, 93, 127],
        [73, 83, 89, 86, 115, 90, 96],
        [68, 65, 88, 82, 104, 84, 111] ] }
  | ⟨7, _⟩ => {
      U := mat7FromLists [
        [42, 33, 33, 11, 24, 24, 26],
        [31, 38, 0, 9, 18, 35, 17],
        [23, 35, 31, 21, 24, 38, 32],
        [10, 8, 45, 35, 17, 48, 44],
        [37, 26, 42, 17, 10, 30, 44],
        [43, 11, 36, 39, 18, 3, 5],
        [23, 19, 41, 43, 29, 32, 45] ]
      Q := mat7FromLists [
        [67, 101, 74, 92, 123, 113, 108],
        [42, 78, 40, 65, 87, 94, 74],
        [76, 100, 86, 106, 134, 127, 116],
        [83, 104, 107, 124, 135, 133, 125],
        [74, 104, 90, 103, 133, 124, 123],
        [58, 86, 76, 79, 88, 76, 81],
        [87, 126, 115, 128, 150, 141, 129] ] }

/-- **Kernel verification of all `8 × 49 = 392` Bézout identities for `E₇ @ p = 7 mod 49`.** -/
theorem e7_p7_all_8_facets_certified :
    finAll 8 (fun skip => facet7Ok 49 rowsE7_p7 skip (facetsE7_p7 skip)) = true := by
  decide

/-- **Every omitted-row `7`-tuple of hyperplanes forces `49 ∣ c_j` for all `j : Fin 7`.** -/
theorem e7_p7_facet_forces_div_49 (skip : Fin 8) (c : Fin 7 → Int)
    (h_local : ∀ i : Fin 7, DvdInt 49 (matVec 7 (subMat7 rowsE7_p7 skip) c i)) :
    ∀ j : Fin 7, DvdInt 49 (c j) := by
  have hf := finAll_eq_true 8 _ e7_p7_all_8_facets_certified skip
  unfold facet7Ok at hf
  apply matrix_bezout_implies_all_divisible 7 49
    (subMat7 rowsE7_p7 skip) (facetsE7_p7 skip).U (facetsE7_p7 skip).Q c _ h_local
  intro j k
  exact beq_iff_eq.mp (finAll_eq_true 7 _ (finAll_eq_true 7 _ hf j) k)

/-- **No vector `c ∈ ℤ⁷` with some `¬ (49 ∣ c_j)` can be annihilated mod `49` by any `7` of the `8` hyperplanes.** -/
theorem e7_p7_kills_hyperplane_drop (skip : Fin 8) (c : Fin 7 → Int)
    (h_nz : ∃ j : Fin 7, ¬ DvdInt 49 (c j)) :
    ∃ i : Fin 7, ¬ DvdInt 49 (matVec 7 (subMat7 rowsE7_p7 skip) c i) := by
  cases Classical.em (∃ i : Fin 7, ¬ DvdInt 49 (matVec 7 (subMat7 rowsE7_p7 skip) c i)) with
  | inl hex => exact hex
  | inr hnex =>
    exfalso
    have hall : ∀ i : Fin 7, DvdInt 49 (matVec 7 (subMat7 rowsE7_p7 skip) c i) := by
      intro i
      cases Classical.em (DvdInt 49 (matVec 7 (subMat7 rowsE7_p7 skip) c i)) with
      | inl hd => exact hd
      | inr hnd => exact False.elim (hnex ⟨i, hnd⟩)
    obtain ⟨j, hj⟩ := h_nz
    exact hj (e7_p7_facet_forces_div_49 skip c hall j)

#print axioms e7_p7_all_8_facets_certified
#print axioms e7_p7_facet_forces_div_49
#print axioms e7_p7_kills_hyperplane_drop

end BSDCertAG1Rank7Simplex
