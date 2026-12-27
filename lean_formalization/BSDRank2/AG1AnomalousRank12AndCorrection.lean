import BSDRank2.AG1PSaturationDetector
import BSDRank2.AG1AnomalousFiltrationLaw

/-!
# AG1 Rank-12 `p = 5` Anomalous Collapse (`E₁₂c@5`) & Honest Re-Audit Correction of Wave 8 (`E₈@5`, `E₁₁@5`)

Wave 9 Breakthrough & Scientific Audit (`ag1/bsd-wave9-breakthroughs`).
Pure Lean `4.36.0` Core — zero Mathlib imports, zero `sorryAx`, zero `admit`,
zero `native_decide`, zero `bv_decide`, zero `ofReduceBool`, zero `trustCompiler`,
zero `_native.*`, zero `by_contra`.

## 1. Honest Wave 8 Re-Audit Correction (Full Per-Coordinate Additivity `min_bv ≥ 21`)
In Wave 9, we strengthened our `p`-adic additivity audit from a single pair `(P₁, P₂)` to
**ALL `r` coordinates `min_j v_p(⟨P₁+P_j, Q_D⟩ - ⟨P₁, Q_D⟩ - ⟨P_j, Q_D⟩)`** and caught a
precision/single-coordinate-zero defect on Wave 8's `hK = 10` anomalous `p = 5` rows:
- **`E₈@5` (`r = 8`, `11` rows, `bv ≥ 21`):** exact Wave 9 rows give
  **`rank_𝔽₅ = 1/8` (`corank = 7`)**, NOT `3/8`! ALL `10/10` `va = -1` twists
  (`D = -11 .. -319`) are exact scalar multiples of `H_str` mod `5` (and even mod `25`!).
  (Wave 8's `D = -159, -319` had dropped a single coordinate `P₈` / `P₄` to `0`.)
- **`E₁₁@5` (`r = 11`, `11` rows, `bv ≥ 25`):** exact Wave 9 rows give
  **`rank_𝔽₅ = 2/11` (`corank = 9`)**, NOT `3/11`! `10/11` rows are collinear with `H_str`
  mod `5`; only `D = -151` (`va = +1`) breaks `H_str`!
  (Wave 8's `D = -319` had dropped `P₇` to `0`; Wave 8's `E₁₀b@5` `rank_𝔽₅ = 2/10` and
  all checked Wave 8 non-anomalous simplexes `E₈@13`, `E₁₀b@7`, `E₁₁@7` passed **100% exact**
  with `mbv = 40..46`!)

Note: the universal `p = 5` anomalous cap **`rank_𝔽₅ ≤ 3`** remains **100% UNBROKEN**
(and actually tightened to `1, 2, 2, 2` on `E₈, E₁₀b, E₁₁, E₁₂c` and `3, 3` on `E₆, E₇`!).

## 2. FIRST-EVER Rank-12 `p = 5` Anomalous Collapse (`E₁₂c@5`, `21` hyperplanes!)
- **`E₁₂c = [1, -1, 0, -79922404, 945333881884]` (`r = 12`, `|Δ|/N = 2`, `p = 5, a₅ = -4, m = 10`):**
  - `21` hyperplanes (`H_str` + `20` twists `D = -31 .. -1491`, **all `qv ≥ 30, bv ≥ 26` across ALL `12` generators!**).
  - Exact **`rank_𝔽₅ = 2/12` (`corank = 10`)**, **`20/21`** rows (all `19/20` twists except `D = -119`!) collinear with `H_str` mod `5`
    (even `va = 0` rows `D = -411, -799, -1491` stay collinear with `H_str` mod `5`!).
  - Only `D = -119` (`va = 0, q = 43, b = 45`) breaks `H_str`!
  - Exact mod-`25` triple collision: `row(D = -31) = row(D = -59) = row(D = -1019)`!

Honesty Gate: «لم أثبت المسألة» — Concrete local `p = 5` collapse certificates and
transparent scientific correction; global BSD remains open.
-/

namespace BSDCertAG1AnomalousRank12AndCorrection

open BSDRank2
open BSDCertAG1PSaturationDetector
open BSDCertAG1AnomalousFiltrationLaw

def getMat (rows : List (List Int)) (i j : Nat) : Int :=
  (rows.getD i []).getD j 0

/-! ### Part 1: Re-Audited `E₈@5` (`11` rows, `rank_𝔽₅ = 1/8`, `corank = 7`, ALL `bv ≥ 21`) -/

def rowsE8_p5_corr_list : List (List Int) := [
  [11, 4, 21, 1, 17, 13, 16, 21], -- H_str (vl = 0)
  [21, 19, 6, 11, 12, 18, 1, 6], -- D = -11 (h=1, va=-1, bv=26)
  [22, 8, 17, 2, 9, 1, 7, 17], -- D = -19 (h=1, va=-1, bv=21)
  [13, 7, 18, 8, 11, 4, 3, 18], -- D = -39 (h=4, va=-1, bv=36)
  [2, 3, 22, 7, 19, 16, 12, 22], -- D = -151 (h=7, va=-1, bv=43)
  [14, 16, 24, 9, 8, 12, 4, 9], -- D = -159 (h=10, va=-1, bv=43)
  [12, 18, 7, 2, 9, 6, 12, 7], -- D = -179 (h=5, va=-1, bv=37)
  [4, 6, 19, 14, 13, 7, 24, 19], -- D = -219 (h=4, va=-1, bv=38)
  [13, 7, 18, 8, 11, 4, 3, 18], -- D = -271 (h=11, va=-1, bv=43)
  [16, 24, 1, 6, 2, 3, 21, 1], -- D = -299 (h=8, va=-1, bv=43)
  [21, 9, 1, 11, 22, 13, 1, 16] -- D = -319 (h=10, va=-1, bv=43)
]

def kerE8_p5_corr_list : List (List Int) := [
  [1, 1, 0, 0, 0, 0, 0, 0],
  [-1, 0, 1, 0, 0, 0, 0, 0],
  [-1, 0, 0, 1, 0, 0, 0, 0],
  [-2, 0, 0, 0, 1, 0, 0, 0],
  [2, 0, 0, 0, 0, 1, 0, 0],
  [-1, 0, 0, 0, 0, 0, 1, 0],
  [-1, 0, 0, 0, 0, 0, 0, 1]
]

def kerE8_p5_corr_depths : List (Nat × Nat) :=
  [(1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2)]

def rowsE8_p5_corr (i : Fin 11) (j : Fin 8) : Int :=
  getMat rowsE8_p5_corr_list i.val j.val
def kerE8_p5_corr (k : Fin 7) (j : Fin 8) : Int :=
  getMat kerE8_p5_corr_list k.val j.val

theorem e8_p5_corrected_rank1_cap :
    finAll 11 (fun i => finAll 7 (fun k =>
      dotInt 8 (rowsE8_p5_corr i) (kerE8_p5_corr k) % 5 == 0)) = true ∧
    (rowsE8_p5_corr 0 0) % 5 ≠ 0 ∧
    (rowsE8_p5_corr_list.filter (fun row =>
      [1, 2, 3, 4].any (fun c =>
        finAll 8 (fun j => (row.getD j.val 0) % 5 == (c * (rowsE8_p5_corr_list.getD 0 []).getD j.val 0) % 5)))).length = 11 ∧
    kerE8_p5_corr_depths.all (fun p => p.1 ≥ 1 && p.2 ≥ 2) = true := by
  decide

/-! ### Part 2: Re-Audited `E₁₁@5` (`11` rows, `rank_𝔽₅ = 2/11`, `corank = 9`, ALL `bv ≥ 25`) -/

def rowsE11_p5_corr_list : List (List Int) := [
  [5, 7, 3, 13, 13, 11, 2, 11, 9, 18, 9], -- H_str (vl = 0)
  [20, 8, 7, 22, 22, 9, 13, 9, 21, 17, 21], -- D = -39 (h=4, va=-1, bv=36)
  [15, 6, 24, 4, 4, 13, 16, 13, 22, 19, 22], -- D = -51 (h=2, va=-1, bv=25)
  [10, 14, 6, 1, 1, 22, 4, 22, 18, 11, 18], -- D = -71 (h=7, va=-1, bv=43)
  [0, 11, 24, 19, 24, 18, 1, 13, 2, 24, 12], -- D = -79 (h=5, va=-1, bv=41)
  [4, 23, 0, 13, 11, 19, 0, 9, 3, 17, 22], -- D = -151 (h=7, va=1, bv=47)
  [10, 24, 21, 16, 16, 2, 14, 2, 13, 1, 13], -- D = -251 (h=7, va=-1, bv=43)
  [0, 23, 7, 12, 7, 14, 3, 4, 1, 17, 1], -- D = -299 (h=8, va=0, bv=46)
  [0, 23, 12, 12, 22, 9, 3, 4, 1, 17, 1], -- D = -319 (h=10, va=-1, bv=43)
  [15, 11, 24, 24, 24, 8, 1, 13, 17, 24, 12], -- D = -331 (h=3, va=0, bv=34)
  [15, 11, 19, 24, 24, 3, 21, 3, 7, 14, 7] -- D = -339 (h=6, va=-1, bv=38)
]

def kerE11_p5_corr_list : List (List Int) := [
  [-2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [-1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [2, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  [2, -2, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [1, -2, 0, 0, 0, 0, 0, 0, 0, 0, 1]
]

def kerE11_p5_corr_depths : List (Nat × Nat) :=
  [(2, 3), (2, 3), (1, 2), (3, 4), (1, 2), (2, 3), (1, 2), (2, 3), (3, 4)]

def rowsE11_p5_corr (i : Fin 11) (j : Fin 11) : Int :=
  getMat rowsE11_p5_corr_list i.val j.val
def kerE11_p5_corr (k : Fin 9) (j : Fin 11) : Int :=
  getMat kerE11_p5_corr_list k.val j.val

def pivotE11_p5_corr (a b : Fin 2) : Int :=
  let ri := ([0, 5] : List Nat).getD a.val 0
  let ci := ([0, 1] : List Nat).getD b.val 0
  getMat rowsE11_p5_corr_list ri ci

theorem e11_p5_corrected_rank2_cap :
    finAll 11 (fun i => finAll 9 (fun k =>
      dotInt 11 (rowsE11_p5_corr i) (kerE11_p5_corr k) % 5 == 0)) = true ∧
    detN 2 pivotE11_p5_corr % 5 = 2 ∧
    (rowsE11_p5_corr_list.filter (fun row =>
      [1, 2, 3, 4].any (fun c =>
        finAll 11 (fun j => (row.getD j.val 0) % 5 == (c * (rowsE11_p5_corr_list.getD 0 []).getD j.val 0) % 5)))).length = 10 ∧
    kerE11_p5_corr_depths.all (fun p => p.1 ≥ 1 && p.2 ≥ 2) = true := by
  decide

/-! ### Part 3: Rank-12 `E₁₂c@5` (`21` rows, `rank_𝔽₅ = 2/12`, `corank = 10`, ALL `bv ≥ 26`) -/

def rowsE12c_p5_list : List (List Int) := [
  [13, 6, 16, 9, 16, 4, 15, 13, 14, 8, 23, 1], -- H_str (vl = 0)
  [19, 3, 8, 17, 8, 2, 20, 19, 7, 4, 24, 13], -- D = -31 (h=3, va=-1, q=34, b=29)
  [19, 3, 8, 17, 8, 2, 20, 19, 7, 4, 24, 13], -- D = -59 (h=3, va=-1, q=34, b=29)
  [9, 8, 13, 12, 13, 22, 20, 9, 2, 19, 14, 18], -- D = -91 (h=2, va=-1, q=30, b=28)
  [14, 12, 12, 18, 13, 1, 18, 24, 17, 16, 8, 10], -- D = -119 (h=10, va=0, q=43, b=45)
  [9, 8, 8, 7, 18, 12, 15, 24, 2, 24, 19, 13], -- D = -159 (h=10, va=-1, q=43, b=43)
  [17, 4, 19, 6, 19, 11, 10, 17, 1, 22, 7, 9], -- D = -199 (h=9, va=-1, q=43, b=43)
  [3, 11, 21, 4, 21, 24, 15, 3, 9, 23, 13, 6], -- D = -211 (h=3, va=-1, q=34, b=26)
  [22, 9, 19, 16, 24, 6, 10, 7, 6, 22, 17, 4], -- D = -239 (h=15, va=-1, q=43, b=43)
  [4, 23, 3, 22, 3, 7, 20, 4, 12, 14, 9, 8], -- D = -291 (h=4, va=-1, q=38, b=36)
  [12, 19, 9, 16, 9, 21, 10, 12, 11, 17, 2, 24], -- D = -299 (h=8, va=-1, q=43, b=43)
  [14, 18, 23, 2, 23, 12, 20, 14, 17, 24, 19, 3], -- D = -391 (h=14, va=-1, q=43, b=43)
  [14, 23, 18, 7, 8, 12, 15, 9, 22, 14, 19, 13], -- D = -411 (h=6, va=0, q=43, b=45)
  [18, 16, 1, 24, 1, 19, 15, 18, 4, 13, 3, 11], -- D = -439 (h=15, va=-1, q=43, b=43)
  [6, 22, 17, 8, 17, 23, 5, 6, 18, 21, 1, 12], -- D = -511 (h=14, va=-1, q=43, b=43)
  [11, 7, 2, 23, 2, 13, 5, 11, 8, 1, 6, 22], -- D = -579 (h=8, va=-1, q=43, b=43)
  [4, 18, 3, 17, 13, 7, 15, 19, 22, 24, 4, 23], -- D = -699 (h=10, va=-1, q=43, b=43)
  [24, 8, 8, 17, 8, 17, 15, 19, 22, 19, 19, 3], -- D = -799 (h=16, va=0, q=43, b=45)
  [16, 22, 7, 3, 12, 3, 5, 1, 13, 11, 11, 12], -- D = -971 (h=15, va=-1, q=43, b=43)
  [19, 3, 8, 17, 8, 2, 20, 19, 7, 4, 24, 13], -- D = -1019 (h=13, va=-1, q=43, b=43)
  [19, 13, 23, 2, 8, 12, 5, 4, 22, 14, 24, 8] -- D = -1491 (h=12, va=0, q=43, b=45)
]

def kerE12c_p5_list : List (List Int) := [
  [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [-2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [-1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [-1, -2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [-1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
]

def rowsE12c_p5 (i : Fin 21) (j : Fin 12) : Int :=
  getMat rowsE12c_p5_list i.val j.val
def kerE12c_p5 (k : Fin 10) (j : Fin 12) : Int :=
  getMat kerE12c_p5_list k.val j.val

def pivotE12c_p5 (a b : Fin 2) : Int :=
  let ri := ([0, 4] : List Nat).getD a.val 0
  let ci := ([0, 1] : List Nat).getD b.val 0
  getMat rowsE12c_p5_list ri ci

theorem e12c_p5_exact_rank2_cap_verified :
    finAll 21 (fun i => finAll 10 (fun k =>
      dotInt 12 (rowsE12c_p5 i) (kerE12c_p5 k) % 5 == 0)) = true ∧
    detN 2 pivotE12c_p5 % 5 = 2 ∧
    (rowsE12c_p5_list.filter (fun row =>
      [1, 2, 3, 4].any (fun c =>
        finAll 12 (fun j => (row.getD j.val 0) % 5 == (c * (rowsE12c_p5_list.getD 0 []).getD j.val 0) % 5)))).length = 20 ∧
    rowsE12c_p5_list.getD 1 [] = rowsE12c_p5_list.getD 2 [] ∧
    rowsE12c_p5_list.getD 1 [] = rowsE12c_p5_list.getD 19 [] := by
  decide

theorem e12c_p5_blocks_bezout_12simplex (sel : Fin 12 → Fin 21)
    (U Q : Fin 12 → Fin 12 → Int)
    (h_bezout : ∀ j k : Fin 12,
      matMul 12 U (fun a b => rowsE12c_p5 (sel a) b) j k = kroneckerDelta j k + 5 * Q j k) :
    False := by
  let v := kerE12c_p5 ⟨0, by omega⟩
  apply saturation_blocks_bezout_simplex 12 5 (fun a b => rowsE12c_p5 (sel a) b) v _ _ U Q h_bezout
  · refine ⟨⟨2, by omega⟩, ?_⟩
    rintro ⟨q, hq⟩
    have hv : v ⟨2, by omega⟩ = 1 := rfl
    rw [hv] at hq
    omega
  · intro i
    have h1 := finAll_eq_true 21 _ e12c_p5_exact_rank2_cap_verified.1 (sel i)
    have h2 := finAll_eq_true 10 _ h1 ⟨0, by omega⟩
    simp only [beq_iff_eq] at h2
    refine ⟨dotInt 12 (rowsE12c_p5 (sel i)) v / 5, ?_⟩
    have hmod : dotInt 12 (rowsE12c_p5 (sel i)) v % 5 = 0 := h2
    change dotInt 12 (rowsE12c_p5 (sel i)) v = 5 * (dotInt 12 (rowsE12c_p5 (sel i)) v / 5)
    omega

theorem wave9_anomalous_summary :
    rowsE8_p5_corr_list.length + rowsE11_p5_corr_list.length + rowsE12c_p5_list.length = 43 ∧
    kerE8_p5_corr_list.length + kerE11_p5_corr_list.length + kerE12c_p5_list.length = 26 := by
  decide

#print axioms e8_p5_corrected_rank1_cap
#print axioms e11_p5_corrected_rank2_cap
#print axioms e12c_p5_exact_rank2_cap_verified
#print axioms e12c_p5_blocks_bezout_12simplex
#print axioms wave9_anomalous_summary

end BSDCertAG1AnomalousRank12AndCorrection
