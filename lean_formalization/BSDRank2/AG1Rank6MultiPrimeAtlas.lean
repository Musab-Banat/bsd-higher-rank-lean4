import BSDRank2.ArbitraryRankGeneralization

/-!
# AG1 2nd Rank-6 Projective 6-Simplex (`E₆`, `N = 5187563742`, `p = 13 mod 169`)

Track 2 of the BSD Wave 6 Breakthrough Plan (`ag1/bsd-wave6-breakthroughs`).
Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `bv_decide`,
zero `_native.*`, zero `by_contra`.
Zero overlap with `BSDCert/Wave*` or `BSDRank2/*` on `origin/main` (`db06875`).

Certifies the **2nd full Rank-6 Projective 6-Simplex** (`7` hyperplanes in `ℙ⁵(ℤ/169ℤ)`)
on the minimal Rank-6 elliptic curve `E₆ = [1, 1, 0, -2582, 48720]`
(`N = 5187563742 = 2 · 3 · 2777 · 311341`, `w(E₆) = +1`, `tam = 8`):
- Prime **`p = 13`**, `a_13 = -6`, `m = mt = 20`, modulus **`M = 169 = 13²`**, `v_l = 1`,
  twists `D = [-79, -95, -107, -127, -139, -155]`.
- ALL `7` omitted-row `6×6` minors have **`v_13(det) = 0`** (`v_13 = [0, 0, 0, 0, 0, 0, 0]`).
- Combined with Wave 5 `E₆ @ p = 11 mod 121` (`AG1Rank6Simplex.lean`), this yields
  **2/2 independent Rank-6 Projective 6-Simplices (`504` kernel-verified Bézout equations total)!**
- Note: `p = 5` is anomalous/divisible (`a_5 = -4, m = 10, 5 ∣ m`); `p = 7` had 2 splits; `p = 17` had 5 splits.

Honesty Gate: «لم أثبت المسألة» — Concrete local projective certificate only;
universal Bridge I and Bridge II remain open.
-/

namespace BSDCertAG1Rank6P13Simplex

open BSDRank2

def mat6FromLists (rows : List (List Int)) (i j : Fin 6) : Int :=
  (rows.getD i.val []).getD j.val 0

structure Facet6 where
  U : Fin 6 → Fin 6 → Int
  Q : Fin 6 → Fin 6 → Int

def subMat6 (rows : Fin 7 → Fin 6 → Int) (skip : Fin 7) (r c : Fin 6) : Int :=
  if r.val < skip.val then rows ⟨r.val, by omega⟩ c
  else rows ⟨r.val + 1, by omega⟩ c

def facet6Ok (modM : Int) (rows : Fin 7 → Fin 6 → Int) (skip : Fin 7) (F : Facet6) : Bool :=
  finAll 6 (fun j => finAll 6 (fun k =>
    matMul 6 F.U (subMat6 rows skip) j k == kroneckerDelta j k + modM * F.Q j k))

def rowsE6_p13 : Fin 7 → Fin 6 → Int :=
  fun i j =>
    ([
      [65, 108, 148, 118, 6, 123], -- H_str
      [148, 4, 73, 45, 125, 59], -- D = -79
      [54, 113, 163, 25, 110, 103], -- D = -95
      [63, 160, 31, 166, 27, 21], -- D = -107
      [110, 94, 103, 37, 55, 156], -- D = -127
      [161, 131, 155, 129, 116, 75], -- D = -139
      [50, 2, 15, 60, 138, 151]  -- D = -155
     ].getD i.val []).getD j.val 0

def facetsE6_p13 : Fin 7 → Facet6
  | ⟨0, _⟩ => {
      U := mat6FromLists [
        [126, 44, 53, 155, 139, 39],
        [52, 23, 40, 149, 148, 163],
        [75, 36, 43, 101, 154, 160],
        [92, 95, 162, 67, 88, 38],
        [155, 77, 102, 79, 139, 50],
        [120, 29, 73, 74, 106, 28] ]
      Q := mat6FromLists [
        [389, 277, 332, 246, 308, 317],
        [354, 254, 293, 260, 343, 386],
        [353, 244, 292, 264, 355, 358],
        [310, 325, 286, 293, 269, 245],
        [397, 304, 340, 294, 343, 293],
        [299, 215, 238, 215, 239, 209] ] }
  | ⟨1, _⟩ => {
      U := mat6FromLists [
        [15, 79, 51, 0, 58, 114],
        [143, 75, 66, 136, 18, 33],
        [21, 85, 74, 53, 142, 96],
        [19, 83, 13, 96, 53, 133],
        [111, 167, 121, 115, 148, 98],
        [135, 6, 55, 31, 53, 27] ]
      Q := mat6FromLists [
        [139, 157, 162, 157, 193, 193],
        [219, 294, 312, 231, 148, 321],
        [261, 281, 285, 254, 261, 274],
        [191, 176, 218, 147, 233, 297],
        [386, 477, 495, 394, 351, 457],
        [153, 201, 204, 206, 86, 185] ] }
  | ⟨2, _⟩ => {
      U := mat6FromLists [
        [126, 14, 70, 36, 67, 162],
        [135, 101, 22, 106, 95, 162],
        [57, 137, 103, 19, 49, 107],
        [80, 96, 95, 29, 163, 100],
        [136, 128, 5, 82, 13, 54],
        [60, 123, 65, 130, 120, 159] ]
      Q := mat6FromLists [
        [222, 221, 227, 277, 216, 313],
        [356, 244, 332, 296, 315, 421],
        [271, 187, 194, 257, 247, 237],
        [354, 287, 305, 341, 292, 292],
        [248, 151, 242, 181, 180, 274],
        [401, 270, 321, 315, 358, 410] ] }
  | ⟨3, _⟩ => {
      U := mat6FromLists [
        [144, 167, 42, 19, 105, 83],
        [131, 67, 47, 91, 49, 142],
        [69, 70, 28, 64, 18, 167],
        [32, 26, 57, 18, 118, 29],
        [89, 151, 3, 117, 64, 157],
        [125, 84, 39, 78, 107, 146] ]
      Q := mat6FromLists [
        [352, 217, 354, 265, 302, 327],
        [272, 207, 302, 224, 264, 380],
        [205, 116, 188, 158, 242, 308],
        [186, 161, 216, 142, 168, 162],
        [351, 179, 290, 233, 327, 396],
        [330, 236, 342, 266, 310, 394] ] }
  | ⟨4, _⟩ => {
      U := mat6FromLists [
        [15, 0, 79, 51, 58, 114],
        [118, 41, 73, 13, 153, 77],
        [97, 139, 37, 154, 2, 138],
        [61, 19, 12, 75, 29, 5],
        [24, 21, 133, 65, 77, 1],
        [138, 110, 13, 156, 3, 42] ]
      Q := mat6FromLists [
        [139, 157, 162, 157, 193, 193],
        [278, 257, 341, 261, 252, 283],
        [271, 239, 223, 312, 269, 285],
        [101, 141, 114, 147, 60, 85],
        [168, 226, 241, 165, 167, 149],
        [227, 250, 216, 298, 156, 205] ] }
  | ⟨5, _⟩ => {
      U := mat6FromLists [
        [32, 60, 6, 60, 106, 30],
        [90, 141, 64, 28, 64, 106],
        [16, 42, 17, 131, 161, 71],
        [154, 49, 60, 164, 53, 132],
        [32, 89, 39, 109, 30, 41],
        [101, 49, 152, 37, 157, 26] ]
      Q := mat6FromLists [
        [167, 142, 138, 132, 118, 180],
        [262, 167, 255, 189, 261, 311],
        [223, 237, 177, 214, 174, 265],
        [256, 326, 288, 349, 232, 353],
        [175, 169, 146, 180, 153, 156],
        [254, 290, 361, 186, 217, 356] ] }
  | ⟨6, _⟩ => {
      U := mat6FromLists [
        [26, 9, 161, 27, 168, 100],
        [35, 96, 161, 148, 69, 128],
        [137, 141, 74, 36, 150, 124],
        [60, 95, 66, 154, 123, 102],
        [159, 70, 110, 47, 126, 24],
        [62, 140, 61, 76, 53, 143] ]
      Q := mat6FromLists [
        [284, 321, 381, 184, 240, 323],
        [371, 410, 414, 332, 311, 296],
        [429, 354, 464, 307, 297, 392],
        [362, 378, 354, 333, 250, 295],
        [280, 310, 383, 238, 194, 340],
        [365, 296, 351, 285, 273, 253] ] }

theorem e6_p13_all_7_facets_certified :
    finAll 7 (fun skip => facet6Ok 169 rowsE6_p13 skip (facetsE6_p13 skip)) = true := by
  decide

theorem e6_p13_facet_forces_div_169 (skip : Fin 7) (c : Fin 6 → Int)
    (h_local : ∀ i : Fin 6, DvdInt 169 (matVec 6 (subMat6 rowsE6_p13 skip) c i)) :
    ∀ j : Fin 6, DvdInt 169 (c j) := by
  have hf := finAll_eq_true 7 _ e6_p13_all_7_facets_certified skip
  unfold facet6Ok at hf
  apply matrix_bezout_implies_all_divisible 6 169
    (subMat6 rowsE6_p13 skip) (facetsE6_p13 skip).U (facetsE6_p13 skip).Q c _ h_local
  intro j k
  exact beq_iff_eq.mp (finAll_eq_true 6 _ (finAll_eq_true 6 _ hf j) k)

#print axioms e6_p13_all_7_facets_certified
#print axioms e6_p13_facet_forces_div_169

end BSDCertAG1Rank6P13Simplex
