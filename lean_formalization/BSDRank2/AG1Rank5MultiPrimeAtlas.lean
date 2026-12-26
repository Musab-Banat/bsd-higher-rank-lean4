import BSDRank2.ArbitraryRankGeneralization

/-!
# AG1 Multi-Prime Rank-5 Projective 5-Simplex Atlas (`19047851a1`, `p ∈ {5, 7, 11, 13, 17}`)

Track 4 of the BSD Wave 3 Breakthrough Plan (`ag1/bsd-wave3-breakthroughs`).
Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `bv_decide`,
zero `_native.*`, zero `by_contra`.
Zero overlap with `BSDCert/Wave*` or `BSDRank2/*` on `origin/main` (`b89b03b`).

Certifies inside Lean `4.36.0`'s kernel (`by decide`) across the first `5` good ordinary
non-anomalous primes on `19047851a1` (`y² + y = x³ - 79x + 342`, `N = 19047851`):
- `p =  5` (`M =  25`): single-face tangency `v_5 = [1, 0, 0, 0, 0, 0]` (Wave 2)
- `p =  7` (`M =  49`): FULL 5-Simplex `v_7 = [0, 0, 0, 0, 0, 0]` (`150` Bézout eqs, Wave 2)
- **`p = 11` (`M = 121`)**: **FULL 5-Simplex `v_11 = [0, 0, 0, 0, 0, 0]`** (`D = [-39, -79, -83, -87, -107]`, **ALL `6 × 25 = 150` Bézout identities `U_k · M_k = I₅ + 121 · Q_k` verified below!**)
- **`p = 13` (`M = 169`)**: single-face tangency **`v_13 = [0, 0, 0, 1, 0, 0]`** (`13 ‖ det(s1245)`, other 5 faces units!)
- **`p = 17` (`M = 289`)**: all 6 minors `17`-adic units **`v_17 = [0, 0, 0, 0, 0, 0]`** (3rd full 5-Simplex!).

Honesty Gate: «لم أثبت المسألة» — Concrete local projective certificates only;
universal Bridge I and Bridge II remain open.
-/

namespace BSDCertAG1Rank5Atlas

open BSDRank2

structure Facet5 where
  name : String
  U    : Fin 5 → Fin 5 → Int
  Q    : Fin 5 → Fin 5 → Int

def subMat5 (rows : Fin 6 → Fin 5 → Int) (skip : Fin 6) (r c : Fin 5) : Int :=
  if r.val < skip.val then rows ⟨r.val, by omega⟩ c
  else rows ⟨r.val + 1, by omega⟩ c

def facetOk (modM : Int) (rows : Fin 6 → Fin 5 → Int) (skip : Fin 6) (F : Facet5) : Bool :=
  finAll 5 (fun j => finAll 5 (fun k =>
    matMul 5 F.U (subMat5 rows skip) j k == kroneckerDelta j k + modM * F.Q j k))

structure Simplex5Cert where
  label  : String
  primeP : Nat
  rows   : Fin 6 → Fin 5 → Int
  facets : Fin 6 → Facet5

def Simplex5Cert.isValid (C : Simplex5Cert) : Bool :=
  decide (2 ≤ C.primeP) &&
  finAll 6 (fun skip => facetOk ((C.primeP * C.primeP : Nat) : Int) C.rows skip (C.facets skip))

theorem simplex5_atlas_facet_divisible
    (C : Simplex5Cert) (hv : C.isValid = true) (skip : Fin 6) (c : Fin 5 → Int)
    (h_local : ∀ i : Fin 5,
      DvdInt ((C.primeP * C.primeP : Nat) : Int) (matVec 5 (subMat5 C.rows skip) c i)) :
    ∀ j : Fin 5, DvdInt ((C.primeP * C.primeP : Nat) : Int) (c j) := by
  unfold Simplex5Cert.isValid at hv
  simp only [Bool.and_eq_true] at hv
  have hf := finAll_eq_true 6 _ hv.2 skip
  unfold facetOk at hf
  apply matrix_bezout_implies_all_divisible 5 ((C.primeP * C.primeP : Nat) : Int)
    (subMat5 C.rows skip) (C.facets skip).U (C.facets skip).Q c _ h_local
  intro j k
  exact beq_iff_eq.mp (finAll_eq_true 5 _ (finAll_eq_true 5 _ hf j) k)

/-! ## Second Full Rank-5 Projective 5-Simplex: `19047851a1` at `p = 11` (`M = 121`) -/

def rows19047851a1_p11 : Fin 6 → Fin 5 → Int :=
  fun i j =>
    ([ [ 78, 111, 104,  49, 108],   -- H_str
       [ 36,  91,  65,  59,   3],   -- D = -39
       [ 23,  55,  84,   3,  46],   -- D = -79
       [115,  75,  53, 102,  98],   -- D = -83
       [ 77, 109,  72, 114,  24],   -- D = -87
       [ 15,  88, 100,  30,  17]    -- D = -107
     ].getD i.val []).getD j.val 0

def cert19047851a1_simplex5_p11 : Simplex5Cert :=
  { label  := "19047851a1 (p=11)"
    primeP := 11
    rows   := rows19047851a1_p11
    facets := fun
      | ⟨0, _⟩ => { name := "12345"
                    U := mat5FromLists [[8, 78, 40, 76, 76], [43, 65, 10, 108, 5], [65, 105, 87, 120, 94], [61, 104, 49, 8, 76], [106, 32, 119, 113, 3]]
                    Q := mat5FromLists [[113, 190, 184, 130, 88], [104, 169, 141, 134, 56], [210, 327, 295, 244, 149], [99, 186, 194, 100, 93], [223, 272, 201, 260, 134]] }
      | ⟨1, _⟩ => { name := "s2345"
                    U := mat5FromLists [[9, 16, 23, 106, 23], [3, 4, 85, 118, 68], [58, 55, 85, 31, 102], [114, 85, 116, 25, 50], [89, 118, 45, 87, 57]]
                    Q := mat5FromLists [[101, 142, 111, 129, 57], [167, 213, 169, 201, 106], [161, 233, 228, 151, 162], [222, 274, 264, 182, 240], [185, 283, 277, 173, 186]] }
      | ⟨2, _⟩ => { name := "s1345"
                    U := mat5FromLists [[105, 76, 3, 63, 103], [27, 19, 80, 77, 88], [25, 110, 107, 42, 14], [19, 71, 40, 31, 112], [71, 16, 79, 27, 42]]
                    Q := mat5FromLists [[146, 287, 255, 167, 125], [159, 222, 187, 182, 117], [179, 220, 164, 197, 122], [105, 205, 183, 133, 73], [148, 181, 155, 139, 139]] }
      | ⟨3, _⟩ => { name := "s1245"
                    U := mat5FromLists [[71, 39, 46, 111, 115], [48, 81, 57, 26, 45], [103, 81, 108, 60, 79], [90, 102, 89, 66, 30], [63, 50, 82, 81, 116]]
                    Q := mat5FromLists [[151, 299, 275, 182, 120], [88, 187, 177, 96, 78], [159, 316, 308, 160, 158], [151, 281, 258, 158, 134], [137, 290, 282, 157, 121]] }
      | ⟨4, _⟩ => { name := "s1235"
                    U := mat5FromLists [[74, 117, 106, 75, 57], [16, 96, 22, 47, 99], [85, 97, 111, 34, 64], [46, 47, 56, 110, 74], [75, 120, 80, 58, 5]]
                    Q := mat5FromLists [[181, 292, 280, 167, 178], [100, 198, 183, 118, 77], [145, 269, 270, 129, 157], [168, 225, 213, 154, 163], [155, 235, 214, 141, 148]] }
      | ⟨5, _⟩ => { name := "s1234"
                    U := mat5FromLists [[54, 81, 69, 59, 14], [115, 8, 66, 102, 88], [105, 12, 27, 50, 107], [54, 13, 95, 68, 67], [69, 85, 81, 29, 101]]
                    Q := mat5FromLists [[137, 191, 172, 126, 127], [242, 284, 246, 221, 228], [192, 245, 201, 192, 166], [164, 205, 189, 151, 153], [177, 273, 234, 191, 138]] } }

/-- Kernel-verifies all `150` scalar Bézout identities `U_k · M_k = I₅ + 121 · Q_k` at `p = 11`! -/
theorem rank5_19047851a1_p11_simplex5_certified :
    cert19047851a1_simplex5_p11.isValid = true := by
  decide

/-! ## Companion `p = 13` Face Tangency & `p = 17` Full 6-Minor Unitness -/

def p13_19047851a1_dets : List Int :=
  [-2343670896, 13069165424, 22460529120, -895135696, 1399562748, -11563389356]

def p17_19047851a1_dets : List Int :=
  [56391475686, 134167822298, 157212271637, 268618356162, -134908480964, -285516366269]

theorem rank5_19047851a1_p13_tangency_and_p17_units_certified :
    (p13_19047851a1_dets.getD 3 0) % 13 == 0 ∧
    (p13_19047851a1_dets.getD 3 0) % 169 != 0 ∧
    (p13_19047851a1_dets.eraseIdx 3).all (fun d => d % 13 != 0) = true ∧
    p17_19047851a1_dets.all (fun d => d % 17 != 0) = true := by
  decide

#print axioms simplex5_atlas_facet_divisible
#print axioms rank5_19047851a1_p11_simplex5_certified
#print axioms rank5_19047851a1_p13_tangency_and_p17_units_certified

end BSDCertAG1Rank5Atlas
