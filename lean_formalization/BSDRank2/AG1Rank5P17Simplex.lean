import BSDRank2.ArbitraryRankGeneralization

/-!
# AG1 Third Full Rank-5 Projective 5-Simplex (`19047851a1 @ p = 17, M = 289`)

Track 3 of the BSD Wave 5 Breakthrough Plan (`ag1/bsd-wave5-breakthroughs`).
Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `bv_decide`,
zero `_native.*`, zero `by_contra`.
Zero overlap with `BSDCert/Wave*` or `BSDRank2/*` on `origin/main` (`7a12c87`).

Completes **3/3 full kernel-verified Rank-5 Projective 5-Simplices** on `19047851a1`
(`p = 7 mod 49` [Wave 2], `p = 11 mod 121` [Wave 3], and **`p = 17 mod 289`** below!),
verifying all `6 × 25 = 150` scalar Bézout identities `U_k · M_k = I₅ + 289 · Q_k` by `decide`
for `D = [-15, -47, -59, -83, -87]`!

Honesty Gate: «لم أثبت المسألة» — Concrete local projective certificate only.
-/

namespace BSDCertAG1Rank5P17

open BSDRank2

structure Facet5P17 where
  U : Fin 5 → Fin 5 → Int
  Q : Fin 5 → Fin 5 → Int

def subMat5 (rows : Fin 6 → Fin 5 → Int) (skip : Fin 6) (r c : Fin 5) : Int :=
  if r.val < skip.val then rows ⟨r.val, by omega⟩ c
  else rows ⟨r.val + 1, by omega⟩ c

def facetOk (modM : Int) (rows : Fin 6 → Fin 5 → Int) (skip : Fin 6) (F : Facet5P17) : Bool :=
  finAll 5 (fun j => finAll 5 (fun k =>
    matMul 5 F.U (subMat5 rows skip) j k == kroneckerDelta j k + modM * F.Q j k))

def rows19047851a1_p17 : Fin 6 → Fin 5 → Int :=
  fun i j =>
    ([ [168, 253, 160,  30, 135],
       [ 47, 233, 144, 285,  87],
       [277, 205,  46, 286,   2],
       [146,  76, 104, 102, 185],
       [227,  78,   3,  54, 188],
       [ 81,  55, 110,  92, 276]
     ].getD i.val []).getD j.val 0

def facets19047851a1_p17 : Fin 6 → Facet5P17
  | ⟨0, _⟩ => { U := mat5FromLists [[211, 250, 224, 11, 240], [211, 54, 55, 230, 16], [201, 45, 282, 239, 107], [93, 273, 28, 183, 19], [9, 253, 100, 24, 113]]
                Q := mat5FromLists [[463, 455, 317, 613, 445], [299, 288, 142, 329, 264], [436, 353, 252, 421, 499], [440, 329, 109, 412, 185], [345, 241, 124, 335, 192]] }
  | ⟨1, _⟩ => { U := mat5FromLists [[19, 41, 213, 263, 280], [19, 134, 44, 193, 56], [140, 239, 277, 12, 204], [233, 22, 30, 216, 38], [209, 266, 268, 195, 264]]
                Q := mat5FromLists [[443, 226, 203, 256, 584], [329, 186, 71, 204, 217], [517, 407, 293, 416, 447], [352, 293, 160, 109, 305], [739, 545, 357, 500, 650]] }
  | ⟨2, _⟩ => { U := mat5FromLists [[49, 184, 150, 235, 115], [110, 115, 113, 31, 278], [188, 121, 234, 25, 229], [235, 282, 257, 60, 27], [23, 73, 254, 253, 131]]
                Q := mat5FromLists [[351, 316, 219, 320, 437], [242, 280, 265, 259, 444], [331, 374, 336, 299, 509], [367, 522, 374, 413, 424], [389, 239, 193, 253, 485]] }
  | ⟨3, _⟩ => { U := mat5FromLists [[203, 223, 40, 72, 135], [95, 23, 165, 45, 216], [93, 20, 178, 210, 29], [206, 239, 30, 10, 42], [199, 35, 87, 108, 30]]
                Q := mat5FromLists [[287, 431, 282, 337, 338], [313, 272, 173, 273, 288], [401, 286, 103, 254, 215], [207, 405, 254, 302, 215], [298, 299, 154, 171, 203]] }
  | ⟨4, _⟩ => { U := mat5FromLists [[115, 242, 141, 127, 41], [40, 71, 192, 260, 85], [29, 244, 15, 250, 92], [258, 57, 36, 122, 45], [67, 208, 94, 46, 178]]
                Q := mat5FromLists [[317, 437, 268, 448, 248], [374, 313, 214, 383, 289], [223, 316, 265, 376, 335], [268, 338, 238, 176, 259], [236, 339, 240, 378, 294]] }
  | ⟨5, _⟩ => { U := mat5FromLists [[175, 32, 59, 1, 233], [108, 122, 22, 175, 187], [72, 238, 120, 73, 114], [56, 186, 235, 26, 150], [257, 121, 27, 225, 208]]
                Q := mat5FromLists [[347, 284, 125, 152, 244], [339, 305, 189, 250, 321], [322, 390, 205, 408, 227], [419, 413, 172, 459, 198], [472, 457, 290, 291, 436]] }

theorem rank5_19047851a1_p17_simplex5_certified :
    finAll 6 (fun skip => facetOk 289 rows19047851a1_p17 skip (facets19047851a1_p17 skip)) = true := by
  decide

theorem rank5_19047851a1_p17_facet_divisible (skip : Fin 6) (c : Fin 5 → Int)
    (h_local : ∀ i : Fin 5, DvdInt 289 (matVec 5 (subMat5 rows19047851a1_p17 skip) c i)) :
    ∀ j : Fin 5, DvdInt 289 (c j) := by
  have hf := finAll_eq_true 6 _ rank5_19047851a1_p17_simplex5_certified skip
  unfold facetOk at hf
  apply matrix_bezout_implies_all_divisible 5 289
    (subMat5 rows19047851a1_p17 skip) (facets19047851a1_p17 skip).U (facets19047851a1_p17 skip).Q c _ h_local
  intro j k
  exact beq_iff_eq.mp (finAll_eq_true 5 _ (finAll_eq_true 5 _ hf j) k)

#print axioms rank5_19047851a1_p17_simplex5_certified
#print axioms rank5_19047851a1_p17_facet_divisible

end BSDCertAG1Rank5P17
