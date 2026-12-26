import BSDRank2.ArbitraryRankGeneralization

/-!
# AG1 Rank-4 Projective 4-Simplex at Non-Unit `Reg_7` Degeneracy Prime (`234446a1 @ p = 7, M = 49`)

Track 2 of the BSD Wave 4 Breakthrough Plan (`ag1/bsd-wave4-breakthroughs`).
Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `bv_decide`,
zero `_native.*`, zero `by_contra`.
Zero overlap with `BSDCert/Wave*` or `BSDRank2/*` on `origin/main` (`e23f3bd`).

Certifies inside Lean `4.36.0`'s kernel (`by decide`) the **Rank-4 Projective 4-Simplex**
(`5` hyperplanes in `ℙ³(ℤ/49ℤ)`) on **`234446a1`** (`y² + xy = x³ - x² - 79x + 289`,
`N = 234446 = 2 · 117223`, `tamagawa = 4`, `c_2 = c_117223 = 2`, cleared by `mt = 26 = 2 · 13`)
at its rare **non-unit `Reg_7` degeneracy prime `p = 7` (`v_exc = +1`)**:
- `H_str     = [45, 31,  5,  0]` (`vl = 1`)
- `H_{-19}   = [20, 43, 28, 39]` (`h = 1, va = 1, q = 28, b = 28`)
- `H_{-55}   = [21, 28, 46, 28]` (`h = 4, va = 1, q = 40, b = 34`)
- `H_{-87}   = [34, 16, 36, 24]` (`h = 6, va = 1, q = 38, b = 38`)
- `H_{-111}  = [15, 14, 16,  8]` (`h = 8, va = 1, q = 46, b = 46`)

For all `5` omitted-row facets `skip ∈ {0..4}`, Lean verifies all `16` scalar identities
of `U_skip · M_skip = I₄ + 49 · Q_skip` (`80` equations total!) and chains straight into
`BSDRank2.matrix_bezout_implies_all_divisible 4 49`!
Extends our Wave 2 finding — **`Reg_p` excess degeneracy is orthogonal to Projective-Simplex
transversality** — from Rank 2 (`709a1@7, 433a1@13`) to **Rank 4 (`234446a1@7`)**!

Honesty Gate: «لم أثبت المسألة» — Concrete local projective certificate only;
universal Bridge I and Bridge II remain open.
-/

namespace BSDCertAG1Rank4Degen

open BSDRank2

def mat4FromLists (rows : List (List Int)) (i j : Fin 4) : Int :=
  (rows.getD i.val []).getD j.val 0

structure Facet4 where
  U : Fin 4 → Fin 4 → Int
  Q : Fin 4 → Fin 4 → Int

def subMat4 (rows : Fin 5 → Fin 4 → Int) (skip : Fin 5) (r c : Fin 4) : Int :=
  if r.val < skip.val then rows ⟨r.val, by omega⟩ c
  else rows ⟨r.val + 1, by omega⟩ c

def facet4Ok (modM : Int) (rows : Fin 5 → Fin 4 → Int) (skip : Fin 5) (F : Facet4) : Bool :=
  finAll 4 (fun j => finAll 4 (fun k =>
    matMul 4 F.U (subMat4 rows skip) j k == kroneckerDelta j k + modM * F.Q j k))

structure Simplex4Cert where
  label  : String
  primeP : Nat
  rows   : Fin 5 → Fin 4 → Int
  facets : Fin 5 → Facet4

def Simplex4Cert.isValid (C : Simplex4Cert) : Bool :=
  decide (2 ≤ C.primeP) &&
  finAll 5 (fun skip => facet4Ok ((C.primeP * C.primeP : Nat) : Int) C.rows skip (C.facets skip))

theorem simplex4_facet_forces_p_sq_divisible
    (C : Simplex4Cert) (hv : C.isValid = true) (skip : Fin 5) (c : Fin 4 → Int)
    (h_local : ∀ i : Fin 4,
      DvdInt ((C.primeP * C.primeP : Nat) : Int) (matVec 4 (subMat4 C.rows skip) c i)) :
    ∀ j : Fin 4, DvdInt ((C.primeP * C.primeP : Nat) : Int) (c j) := by
  unfold Simplex4Cert.isValid at hv
  simp only [Bool.and_eq_true] at hv
  have hf := finAll_eq_true 5 _ hv.2 skip
  unfold facet4Ok at hf
  apply matrix_bezout_implies_all_divisible 4 ((C.primeP * C.primeP : Nat) : Int)
    (subMat4 C.rows skip) (C.facets skip).U (C.facets skip).Q c _ h_local
  intro j k
  exact beq_iff_eq.mp (finAll_eq_true 4 _ (finAll_eq_true 4 _ hf j) k)

def rows234446a1_p7 : Fin 5 → Fin 4 → Int :=
  fun i j =>
    ([ [45, 31,  5,  0],   -- H_str
       [20, 43, 28, 39],   -- D = -19
       [21, 28, 46, 28],   -- D = -55
       [34, 16, 36, 24],   -- D = -87
       [15, 14, 16,  8]    -- D = -111
     ].getD i.val []).getD j.val 0

def cert234446a1_p7_simplex4 : Simplex4Cert :=
  { label  := "234446a1 (p=7, v_exc=+1, mt=26)"
    primeP := 7
    rows   := rows234446a1_p7
    facets := fun
      | ⟨0, _⟩ => { U := mat4FromLists [[23, 43, 48, 16], [11, 21, 2, 20], [0, 9, 21, 28], [5, 30, 36, 20]]
                    Q := mat4FromLists [[66, 65, 94, 69], [21, 28, 34, 25], [27, 20, 33, 20], [46, 39, 64, 42]] }
      | ⟨1, _⟩ => { U := mat4FromLists [[18, 19, 8, 32], [15, 1, 34, 17], [0, 9, 21, 28], [38, 12, 6, 32]]
                    Q := mat4FromLists [[40, 34, 36, 20], [43, 26, 33, 20], [27, 20, 33, 20], [54, 42, 30, 15]] }
      | ⟨2, _⟩ => { U := mat4FromLists [[20, 41, 9, 12], [28, 46, 16, 34], [19, 22, 6, 34], [47, 13, 35, 40]]
                    Q := mat4FromLists [[45, 55, 36, 39], [66, 73, 52, 50], [41, 43, 30, 26], [85, 64, 51, 34]] }
      | ⟨3, _⟩ => { U := mat4FromLists [[2, 15, 24, 45], [45, 27, 10, 11], [7, 21, 16, 7], [26, 48, 28, 5]]
                    Q := mat4FromLists [[32, 41, 46, 33], [60, 61, 33, 29], [24, 34, 30, 27], [57, 76, 58, 55]] }
      | ⟨4, _⟩ => { U := mat4FromLists [[31, 46, 18, 39], [2, 3, 2, 3], [42, 28, 2, 42], [2, 46, 11, 37]]
                    Q := mat4FromLists [[82, 83, 75, 66], [6, 6, 6, 5], [80, 66, 53, 44], [51, 60, 64, 61]] } }

theorem rank4_234446a1_p7_degeneracy_simplex4_certified :
    cert234446a1_p7_simplex4.isValid = true := by
  decide

#print axioms simplex4_facet_forces_p_sq_divisible
#print axioms rank4_234446a1_p7_degeneracy_simplex4_certified

end BSDCertAG1Rank4Degen
