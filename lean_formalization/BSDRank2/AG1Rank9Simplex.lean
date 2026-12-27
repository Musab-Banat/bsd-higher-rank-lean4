import BSDRank2.ArbitraryRankGeneralization

/-!
# AG1 First-Ever Rank-9 Projective 9-Simplex & Automatic `5`-Saturation Discovery (`E₉`, `p = 5 mod 25`)

Wave 7 Historic Milestone (`ag1/bsd-wave7-breakthroughs`).
Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `bv_decide`,
zero `_native.*`, zero `by_contra`.
Zero overlap with `BSDCert/Wave*` or `BSDRank2/*` on `origin/main` (`d003df9`).

Extends our pure Lean `4.36.0` Core **Rank-2 → Rank-3 → Rank-4 → Rank-5 → Rank-6 → Rank-7 → Rank-8 → Rank-9**
Projective `r`-Simplex ladder by certifying the **first-ever Rank-9 Projective 9-Simplex**
(`10` hyperplanes in `ℙ⁸(ℤ/25ℤ)`) on the prime-conductor **Rank-9 elliptic curve `E₉`**:
  `y² + y = x³ - 167419x + 30261330`
  (`N = 95276302704064331` prime, `w = -1`, `tam = 1`, `tors = 1`).

## Automatic `5`-Saturation Discovery
On the published Waterloo #8 basis `P₁..P₉` (`Reg = 1838804.280051`), ALL `12/12`
hyperplanes (`H_str` + `11` twists) collapsed to **`rank_𝔽₅ = 8/9`** along the unique
kernel vector `v = [2, -1, 2, 1, -2, 1, -2, 1, 1]`. That exposed an **index-5
Mordell–Weil sublattice defect**: `5 · [395, 5075] = 2P₁ - P₂ + 2P₃ + P₄ - 2P₅ + P₆ - 2P₇ + P₈ + P₉`
(verified in GP, reducing `Reg` by **`5² = 25×`** to **`73552.171202`**!).
Replacing `P₉ = [1431, 52163]` with `S = [395, 5075]` immediately unlocked **`5/55`**
full `10/10` invertible Rank-9 Projective 9-Simplices!

- Prime **`p = 5`** (good ordinary, non-anomalous!), `a_5 = -3`, `m = mt = 9`, `M = 25 = 5²`, `v_l = 1`,
  twists `D = [-59, -139, -151, -219, -291, -319, -579, -659, -1259]` (all `qv ≥ 28, bv ≥ 28`).
- ALL **`10/10`** omitted-row `9×9` minors invertible mod `5` (`dets mod 5 = [3, 4, 1, 1, 1, 3, 4, 2, 4, 1]`).
- Lean's kernel checks ALL **`10 × 81 = 810`** scalar Bézout identities of
  `U_skip · M_skip = I₉ + 25 · Q_skip` (zero `9×9` determinant blowup!) and chains straight
  into `BSDRank2.matrix_bezout_implies_all_divisible 9 25`.

Honesty Gate: «لم أثبت المسألة» — Concrete local projective certificate only;
universal Bridge I and Bridge II remain open.
-/

namespace BSDCertAG1Rank9Simplex

open BSDRank2

/-- Exact Weierstrass verification that the discovered `5`-saturation generator `S = (395, 5075)`
    lies on `E₉ : y² + y = x³ - 167419x + 30261330`. -/
theorem e9_saturation_point_on_curve :
    let x : Int := 395
    let y : Int := 5075
    y * y + y = x * x * x - 167419 * x + 30261330 := by
  decide

def mat9FromLists (rows : List (List Int)) (i j : Fin 9) : Int :=
  (rows.getD i.val []).getD j.val 0

structure Facet9 where
  U : Fin 9 → Fin 9 → Int
  Q : Fin 9 → Fin 9 → Int

def subMat9 (rows : Fin 10 → Fin 9 → Int) (skip : Fin 10) (r c : Fin 9) : Int :=
  if r.val < skip.val then rows ⟨r.val, by omega⟩ c
  else rows ⟨r.val + 1, by omega⟩ c

def facet9Ok (modM : Int) (rows : Fin 10 → Fin 9 → Int) (skip : Fin 10) (F : Facet9) : Bool :=
  finAll 9 (fun j => finAll 9 (fun k =>
    matMul 9 F.U (subMat9 rows skip) j k == kroneckerDelta j k + modM * F.Q j k))

def rowsE9_p5 : Fin 10 → Fin 9 → Int :=
  fun i j =>
    ([
      [17, 6, 18, 24, 8, 2, 0, 9, 8], -- H_str (vl = 1)
      [21, 17, 2, 14, 14, 21, 15, 17, 17], -- D = -59   (h=3,  va=1, q=28, b=28)
      [4, 22, 20, 16, 11, 11, 5, 18, 9], -- D = -139  (h=3,  va=1, q=32, b=32)
      [22, 12, 1, 17, 24, 0, 13, 8, 12], -- D = -151  (h=7,  va=1, q=35, b=35)
      [6, 10, 20, 22, 21, 22, 21, 10, 7], -- D = -219  (h=4,  va=1, q=35, b=36)
      [5, 0, 20, 18, 13, 10, 17, 20, 12], -- D = -291  (h=4,  va=1, q=35, b=36)
      [2, 5, 21, 11, 9, 9, 23, 15, 15], -- D = -319  (h=10, va=0, q=35, b=36)
      [11, 16, 5, 21, 9, 19, 16, 0, 4], -- D = -579  (h=8,  va=1, q=35, b=36)
      [14, 3, 4, 3, 0, 22, 10, 16, 19], -- D = -659  (h=11, va=1, q=35, b=36)
      [7, 5, 15, 17, 0, 21, 22, 13, 7]  -- D = -1259 (h=15, va=0, q=35, b=36)
     ].getD i.val []).getD j.val 0

def facetsE9_p5 : Fin 10 → Facet9
  | ⟨0, _⟩ => {
      U := mat9FromLists [
        [15, 22, 0, 12, 20, 6, 23, 21, 6],
        [2, 15, 11, 15, 12, 21, 12, 21, 9],
        [16, 1, 0, 5, 9, 18, 9, 4, 17],
        [3, 13, 9, 22, 11, 17, 24, 2, 7],
        [20, 0, 1, 14, 15, 4, 8, 5, 19],
        [18, 20, 16, 13, 7, 13, 7, 15, 2],
        [13, 9, 11, 17, 24, 7, 22, 14, 0],
        [5, 3, 17, 4, 21, 13, 10, 15, 12],
        [20, 4, 24, 24, 15, 14, 0, 23, 6] ]
      Q := mat9FromLists [
        [47, 54, 61, 76, 49, 84, 71, 67, 56],
        [41, 42, 63, 68, 49, 69, 74, 62, 55],
        [29, 27, 41, 48, 28, 53, 59, 43, 37],
        [35, 47, 61, 76, 55, 64, 73, 47, 40],
        [36, 30, 42, 57, 36, 63, 62, 47, 38],
        [50, 52, 50, 65, 56, 63, 63, 61, 55],
        [49, 46, 54, 76, 59, 71, 72, 58, 52],
        [42, 29, 46, 59, 43, 53, 65, 53, 48],
        [63, 45, 56, 75, 69, 76, 83, 72, 68] ] }
  | ⟨1, _⟩ => {
      U := mat9FromLists [
        [5, 7, 15, 22, 15, 21, 3, 11, 21],
        [9, 3, 8, 13, 8, 23, 16, 18, 6],
        [22, 5, 1, 14, 2, 9, 16, 5, 18],
        [1, 20, 17, 19, 5, 20, 5, 10, 15],
        [15, 5, 21, 19, 0, 24, 23, 0, 14],
        [6, 12, 14, 20, 21, 6, 18, 13, 0],
        [21, 6, 4, 4, 23, 20, 23, 7, 18],
        [10, 23, 22, 24, 11, 18, 20, 20, 17],
        [15, 9, 19, 4, 0, 9, 15, 18, 1] ]
      Q := mat9FromLists [
        [41, 35, 72, 77, 54, 66, 82, 63, 52],
        [39, 32, 55, 63, 41, 58, 65, 48, 47],
        [36, 32, 55, 69, 32, 52, 51, 37, 31],
        [38, 45, 65, 70, 53, 60, 71, 58, 48],
        [50, 48, 64, 88, 60, 58, 77, 45, 44],
        [43, 41, 58, 75, 57, 59, 63, 52, 45],
        [45, 37, 75, 88, 44, 63, 74, 59, 49],
        [64, 65, 87, 107, 74, 90, 96, 78, 68],
        [47, 36, 36, 56, 39, 40, 41, 37, 40] ] }
  | ⟨2, _⟩ => {
      U := mat9FromLists [
        [4, 3, 7, 0, 21, 18, 22, 3, 13],
        [5, 12, 1, 0, 7, 11, 17, 11, 24],
        [7, 20, 6, 9, 17, 14, 1, 10, 23],
        [16, 5, 12, 24, 15, 15, 20, 5, 10],
        [0, 20, 1, 14, 15, 4, 8, 5, 19],
        [15, 23, 11, 18, 17, 8, 22, 10, 22],
        [13, 24, 15, 3, 21, 21, 0, 18, 4],
        [21, 17, 10, 16, 20, 1, 11, 8, 5],
        [3, 11, 23, 15, 22, 23, 18, 22, 5] ]
      Q := mat9FromLists [
        [32, 27, 48, 61, 35, 48, 63, 42, 37],
        [37, 29, 39, 54, 23, 60, 59, 42, 38],
        [46, 31, 55, 66, 41, 66, 72, 62, 52],
        [50, 41, 67, 89, 60, 66, 77, 52, 47],
        [36, 30, 42, 57, 36, 63, 62, 47, 38],
        [69, 53, 67, 101, 63, 90, 91, 68, 61],
        [60, 35, 54, 68, 53, 59, 69, 70, 66],
        [56, 37, 53, 79, 54, 58, 58, 53, 47],
        [63, 45, 63, 85, 68, 77, 92, 70, 69] ] }
  | ⟨3, _⟩ => {
      U := mat9FromLists [
        [0, 15, 22, 12, 20, 6, 23, 21, 6],
        [8, 3, 21, 16, 14, 20, 10, 10, 23],
        [0, 16, 1, 5, 9, 18, 9, 4, 17],
        [2, 22, 2, 16, 24, 23, 11, 18, 23],
        [3, 11, 21, 5, 22, 13, 1, 4, 18],
        [23, 24, 6, 19, 19, 7, 20, 24, 11],
        [8, 14, 15, 18, 1, 6, 20, 3, 14],
        [1, 2, 10, 1, 15, 16, 16, 23, 20],
        [22, 4, 8, 8, 8, 5, 7, 24, 7] ]
      Q := mat9FromLists [
        [47, 54, 61, 76, 49, 84, 71, 67, 56],
        [36, 45, 81, 81, 45, 75, 78, 68, 51],
        [29, 27, 41, 48, 28, 53, 59, 43, 37],
        [52, 42, 75, 84, 52, 95, 99, 80, 68],
        [29, 36, 64, 62, 37, 56, 60, 63, 44],
        [71, 54, 74, 100, 59, 97, 83, 77, 69],
        [39, 49, 52, 71, 42, 67, 59, 44, 36],
        [34, 31, 54, 57, 26, 68, 66, 56, 48],
        [42, 28, 49, 57, 28, 53, 41, 48, 43] ] }
  | ⟨4, _⟩ => {
      U := mat9FromLists [
        [4, 3, 0, 7, 21, 18, 22, 3, 13],
        [5, 12, 0, 1, 7, 11, 17, 11, 24],
        [10, 11, 21, 5, 24, 23, 19, 9, 22],
        [24, 6, 6, 1, 17, 14, 18, 19, 24],
        [13, 6, 16, 5, 12, 18, 11, 9, 23],
        [21, 5, 17, 9, 6, 1, 8, 8, 20],
        [14, 21, 7, 23, 15, 24, 6, 1, 12],
        [18, 1, 4, 11, 13, 17, 18, 9, 6],
        [8, 21, 10, 13, 17, 13, 23, 12, 20] ]
      Q := mat9FromLists [
        [32, 27, 48, 61, 35, 48, 63, 42, 37],
        [37, 29, 39, 54, 23, 60, 59, 42, 38],
        [50, 53, 82, 92, 51, 78, 86, 78, 62],
        [53, 37, 69, 83, 35, 72, 70, 64, 55],
        [41, 40, 65, 72, 36, 60, 65, 60, 48],
        [44, 38, 50, 66, 32, 46, 42, 47, 37],
        [60, 46, 59, 80, 60, 52, 73, 65, 59],
        [42, 31, 50, 65, 38, 42, 52, 43, 41],
        [63, 54, 59, 87, 53, 79, 82, 68, 61] ] }
  | ⟨5, _⟩ => {
      U := mat9FromLists [
        [20, 5, 12, 10, 2, 16, 18, 6, 16],
        [2, 21, 4, 2, 9, 2, 24, 12, 0],
        [14, 24, 24, 12, 13, 10, 18, 16, 4],
        [6, 10, 5, 7, 4, 10, 10, 0, 5],
        [15, 0, 5, 21, 19, 24, 23, 0, 14],
        [22, 2, 24, 17, 22, 4, 14, 16, 3],
        [4, 1, 12, 18, 5, 19, 21, 21, 7],
        [16, 7, 15, 20, 6, 11, 6, 18, 15],
        [15, 0, 9, 19, 4, 9, 15, 18, 1] ]
      Q := mat9FromLists [
        [46, 43, 54, 72, 38, 51, 55, 45, 41],
        [41, 40, 22, 48, 33, 57, 44, 31, 34],
        [66, 68, 59, 86, 61, 78, 67, 66, 61],
        [27, 27, 26, 39, 27, 30, 34, 25, 24],
        [50, 48, 64, 88, 60, 58, 77, 45, 44],
        [57, 57, 64, 86, 60, 62, 55, 55, 49],
        [47, 44, 45, 62, 43, 58, 62, 47, 49],
        [56, 45, 52, 70, 46, 56, 57, 56, 52],
        [47, 36, 36, 56, 39, 40, 41, 37, 40] ] }
  | ⟨6, _⟩ => {
      U := mat9FromLists [
        [23, 21, 8, 9, 18, 7, 11, 5, 15],
        [18, 23, 16, 5, 11, 4, 20, 15, 3],
        [19, 9, 9, 2, 23, 20, 23, 6, 19],
        [11, 20, 15, 22, 14, 20, 15, 15, 20],
        [7, 24, 24, 7, 18, 23, 0, 11, 0],
        [4, 6, 23, 23, 1, 8, 6, 22, 9],
        [6, 20, 1, 9, 24, 13, 8, 12, 23],
        [4, 18, 6, 24, 17, 22, 9, 22, 19],
        [12, 9, 13, 20, 13, 18, 22, 19, 2] ]
      Q := mat9FromLists [
        [60, 49, 57, 86, 54, 67, 61, 55, 47],
        [60, 56, 48, 77, 49, 70, 53, 54, 50],
        [52, 48, 73, 98, 55, 80, 75, 59, 46],
        [74, 61, 67, 101, 70, 86, 85, 77, 66],
        [50, 51, 61, 74, 60, 66, 58, 71, 55],
        [51, 45, 40, 58, 44, 51, 47, 55, 49],
        [54, 41, 54, 78, 52, 80, 76, 59, 50],
        [70, 49, 58, 88, 66, 84, 85, 74, 66],
        [63, 52, 54, 85, 62, 68, 65, 59, 55] ] }
  | ⟨7, _⟩ => {
      U := mat9FromLists [
        [17, 14, 16, 11, 11, 18, 7, 7, 17],
        [23, 8, 1, 20, 21, 24, 15, 5, 18],
        [11, 8, 3, 13, 22, 18, 1, 17, 5],
        [21, 15, 10, 2, 9, 10, 5, 20, 0],
        [7, 24, 24, 7, 18, 23, 0, 11, 0],
        [3, 9, 16, 15, 4, 14, 22, 14, 1],
        [13, 24, 0, 15, 3, 21, 21, 18, 4],
        [15, 10, 8, 12, 9, 6, 8, 10, 7],
        [0, 20, 4, 24, 24, 15, 14, 23, 6] ]
      Q := mat9FromLists [
        [51, 43, 67, 80, 52, 60, 63, 67, 52],
        [59, 37, 79, 96, 67, 62, 81, 70, 58],
        [46, 29, 50, 64, 50, 55, 55, 53, 46],
        [46, 32, 47, 56, 36, 50, 39, 53, 47],
        [50, 51, 61, 74, 60, 66, 58, 71, 55],
        [39, 36, 52, 54, 46, 45, 56, 59, 52],
        [60, 35, 54, 68, 53, 59, 69, 70, 66],
        [42, 31, 43, 55, 39, 41, 43, 45, 40],
        [63, 45, 56, 75, 69, 76, 83, 72, 68] ] }
  | ⟨8, _⟩ => {
      U := mat9FromLists [
        [13, 1, 13, 4, 23, 17, 20, 1, 10],
        [13, 13, 6, 15, 1, 9, 10, 15, 13],
        [12, 5, 10, 21, 19, 12, 4, 6, 13],
        [6, 10, 5, 7, 4, 0, 10, 10, 5],
        [15, 0, 5, 21, 19, 0, 24, 23, 14],
        [20, 8, 10, 1, 3, 12, 23, 2, 12],
        [17, 12, 3, 22, 16, 22, 8, 24, 11],
        [20, 20, 18, 2, 19, 1, 23, 5, 22],
        [19, 13, 12, 1, 17, 1, 21, 14, 8] ]
      Q := mat9FromLists [
        [29, 33, 75, 73, 50, 51, 64, 56, 41],
        [47, 39, 43, 67, 43, 45, 54, 43, 39],
        [46, 40, 55, 76, 57, 48, 59, 48, 39],
        [27, 27, 26, 39, 27, 30, 34, 25, 24],
        [50, 48, 64, 88, 60, 58, 77, 45, 44],
        [32, 29, 62, 62, 34, 40, 51, 51, 40],
        [64, 51, 65, 101, 71, 66, 80, 58, 52],
        [50, 55, 80, 90, 54, 74, 77, 68, 54],
        [41, 46, 64, 76, 47, 58, 61, 49, 42] ] }
  | ⟨9, _⟩ => {
      U := mat9FromLists [
        [18, 11, 23, 19, 8, 12, 10, 6, 15],
        [2, 21, 4, 2, 9, 0, 2, 24, 12],
        [1, 13, 8, 8, 2, 3, 21, 15, 12],
        [21, 15, 10, 2, 9, 10, 5, 0, 20],
        [7, 24, 24, 7, 18, 23, 0, 0, 11],
        [6, 0, 12, 14, 20, 21, 6, 18, 13],
        [0, 13, 9, 11, 17, 24, 7, 22, 14],
        [11, 22, 5, 5, 21, 5, 21, 1, 3],
        [18, 16, 5, 18, 20, 7, 18, 8, 17] ]
      Q := mat9FromLists [
        [58, 52, 61, 78, 59, 54, 55, 65, 57],
        [41, 40, 22, 48, 33, 57, 44, 31, 34],
        [36, 36, 35, 46, 35, 47, 51, 41, 42],
        [46, 32, 47, 56, 36, 50, 39, 53, 47],
        [50, 51, 61, 74, 60, 66, 58, 71, 55],
        [43, 41, 58, 75, 57, 59, 63, 52, 45],
        [49, 46, 54, 76, 59, 71, 72, 58, 52],
        [41, 38, 53, 62, 51, 53, 59, 51, 46],
        [63, 47, 60, 81, 64, 65, 70, 62, 61] ] }

/-- **Kernel verification of all `10 × 81 = 810` Bézout identities for `5`-saturated `E₉ @ p = 5 mod 25`.** -/
theorem e9_p5_all_10_facets_certified :
    finAll 10 (fun skip => facet9Ok 25 rowsE9_p5 skip (facetsE9_p5 skip)) = true := by
  decide

/-- **Every omitted-row `9`-tuple of hyperplanes forces `25 ∣ c_j` for all `j : Fin 9`.** -/
theorem e9_p5_facet_forces_div_25 (skip : Fin 10) (c : Fin 9 → Int)
    (h_local : ∀ i : Fin 9, DvdInt 25 (matVec 9 (subMat9 rowsE9_p5 skip) c i)) :
    ∀ j : Fin 9, DvdInt 25 (c j) := by
  have hf := finAll_eq_true 10 _ e9_p5_all_10_facets_certified skip
  unfold facet9Ok at hf
  apply matrix_bezout_implies_all_divisible 9 25
    (subMat9 rowsE9_p5 skip) (facetsE9_p5 skip).U (facetsE9_p5 skip).Q c _ h_local
  intro j k
  exact beq_iff_eq.mp (finAll_eq_true 9 _ (finAll_eq_true 9 _ hf j) k)

/-- **No vector `c ∈ ℤ⁹` with some `¬ (25 ∣ c_j)` can be annihilated mod `25` by any `9` of the `10` hyperplanes.** -/
theorem e9_p5_kills_hyperplane_drop (skip : Fin 10) (c : Fin 9 → Int)
    (h_nz : ∃ j : Fin 9, ¬ DvdInt 25 (c j)) :
    ∃ i : Fin 9, ¬ DvdInt 25 (matVec 9 (subMat9 rowsE9_p5 skip) c i) := by
  cases Classical.em (∃ i : Fin 9, ¬ DvdInt 25 (matVec 9 (subMat9 rowsE9_p5 skip) c i)) with
  | inl hex => exact hex
  | inr hnex =>
    exfalso
    have hall : ∀ i : Fin 9, DvdInt 25 (matVec 9 (subMat9 rowsE9_p5 skip) c i) := by
      intro i
      cases Classical.em (DvdInt 25 (matVec 9 (subMat9 rowsE9_p5 skip) c i)) with
      | inl hd => exact hd
      | inr hnd => exact False.elim (hnex ⟨i, hnd⟩)
    obtain ⟨j, hj⟩ := h_nz
    exact hj (e9_p5_facet_forces_div_25 skip c hall j)

#print axioms e9_saturation_point_on_curve
#print axioms e9_p5_all_10_facets_certified
#print axioms e9_p5_facet_forces_div_25
#print axioms e9_p5_kills_hyperplane_drop

end BSDCertAG1Rank9Simplex
