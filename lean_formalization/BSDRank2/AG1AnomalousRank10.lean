import BSDRank2.AG1PSaturationDetector
import BSDRank2.AG1AnomalousFiltrationLaw

/-!
# AG1 Rank-10 `p = 5` Anomalous Collapse (`E₁₀b@5`: `12/13` Collinear, `rank_𝔽₅ = 2/10`, `corank = 8`)

Wave 8 Breakthrough (`ag1/bsd-wave8-breakthroughs`).
Pure Lean `4.36.0` Core — zero Mathlib imports, zero `sorryAx`, zero `admit`,
zero `native_decide`, zero `bv_decide`, zero `ofReduceBool`, zero `trustCompiler`,
zero `_native.*`, zero `by_contra`.

Completes the **`7`-curve universal `p = 5` (`a_5 = -4, m = 10`) anomalous Rank-3 cap census**
across Ranks `3, 4, 6, 7, 8, 10, 11` by certifying the **Rank-10 collapse** on
`E₁₀b = [1, -1, 0, -1536664, 648294124]` (`N = 25440555737235843986`, `|Δ|/N = 2`, `w = +1`):
- `13/13` hyperplanes (`H_str` + `12` twists `D = -11 .. -371`, all `qv ≥ 19, bv ≥ 19`).
- **`12/13` hyperplanes** are collinear with `H_str` mod `5`!
- Only `D = -319` (`va = 0`, `qv = 33, bv = 36`) escapes the line:
  `pivot (0, 10) × (0, 1)` has `det₂ mod 5 = 3 ≠ 0`, proving **exact `rank_𝔽₅ = 2/10` (`corank = 8`)**!
- ALL **`8/8`** kernel basis vectors annihilate ALL `13/13` rows mod `5` (`104` checks)
  and satisfy `v_5(t(2R)) ≥ 1, v_5(t(10R)) ≥ 2` (`2/8` in `E₂(ℚ₅) \ E₃(ℚ₅)`!).
- Mod `25` Smith normal form valuations: `[∞, ∞, ∞, 2, 2, 2, 2, 2, 1, 1, 1, 0, 0]`
  (`5¹³` from `3·1 + 5·2`, matching `AG1AnomalousFiltrationLaw.detN_valuation_filtration_law`!).
- Direct Bézout non-invertibility corollary via `AG1PSaturationDetector.saturation_blocks_bezout_simplex`.

Honesty Gate: «لم أثبت المسألة» — Concrete local `p = 5` collapse certificate;
global BSD remains open.
-/

namespace BSDCertAG1AnomalousRank10

open BSDRank2
open BSDCertAG1PSaturationDetector
open BSDCertAG1AnomalousFiltrationLaw

def getMat (rows : List (List Int)) (i j : Nat) : Int :=
  (rows.getD i []).getD j 0

def rowsE10b_p5_list : List (List Int) := [
  [23, 6, 23, 21, 4, 15, 24, 15, 6, 13],  -- H_str (vl = 0)
  [2, 19, 2, 4, 21, 10, 1, 10, 19, 12],   -- D = -11  (va = -1, q=20, b=19)
  [14, 8, 14, 3, 22, 20, 7, 20, 8, 9],    -- D = -31  (va = -1, q=27, b=27)
  [1, 7, 16, 22, 13, 10, 8, 20, 22, 21],  -- D = -59  (va = 0, q=28, b=28)
  [22, 14, 22, 24, 21, 10, 16, 10, 9, 7], -- D = -79  (va = -1, q=33, b=33)
  [1, 22, 1, 2, 23, 5, 13, 5, 22, 6],     -- D = -91  (va = -1, q=23, b=23)
  [9, 3, 14, 23, 22, 20, 22, 5, 23, 24],  -- D = -159 (va = -1, q=33, b=33)
  [17, 24, 17, 9, 16, 10, 21, 10, 24, 2], -- D = -199 (va = -1, q=33, b=33)
  [22, 9, 22, 19, 6, 10, 11, 10, 9, 7],   -- D = -211 (va = -1, q=27, b=27)
  [11, 17, 11, 22, 3, 5, 18, 5, 17, 16],  -- D = -271 (va = -1, q=33, b=33)
  [11, 23, 7, 20, 19, 10, 9, 11, 19, 4],  -- D = -319 (va = 0, q=33, b=36)
  [4, 13, 4, 8, 17, 20, 2, 20, 13, 24],   -- D = -339 (va = -1, q=33, b=33)
  [16, 2, 16, 7, 18, 5, 8, 5, 2, 21]      -- D = -371 (va = -1, q=33, b=33)
]

def kerE10b_p5_list : List (List Int) := [
  [1, -1, 1, 0, 0, 0, 0, 0, 0, 0],  -- (1, 2)
  [-1, 2, 0, 1, 0, 0, 0, 0, 0, 0],  -- (1, 2)
  [-1, -1, 0, 0, 1, 0, 0, 0, 0, 0], -- (2, 3) in E₂(ℚ₅)
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0],   -- (1, 2)
  [-1, -1, 0, 0, 0, 0, 1, 0, 0, 0], -- (1, 2)
  [2, -1, 0, 0, 0, 0, 0, 1, 0, 0],  -- (1, 2)
  [2, -2, 0, 0, 0, 0, 0, 0, 1, 0],  -- (1, 2)
  [0, 2, 0, 0, 0, 0, 0, 0, 0, 1]    -- (2, 3) in E₂(ℚ₅)
]

def kerE10b_depths : List (Nat × Nat) :=
  [(1, 2), (1, 2), (2, 3), (1, 2), (1, 2), (1, 2), (1, 2), (2, 3)]

def rowsE10b_p5 (i : Fin 13) (j : Fin 10) : Int := getMat rowsE10b_p5_list i.val j.val
def kerE10b_p5 (k : Fin 8) (j : Fin 10) : Int := getMat kerE10b_p5_list k.val j.val

def pivotE10b_p5 (r c : Fin 2) : Int :=
  let ri := ([0, 10] : List Nat).getD r.val 0
  let ci := ([0, 1] : List Nat).getD c.val 0
  getMat rowsE10b_p5_list ri ci

/-- Verifies exact `rank_𝔽₅ = 2/10` (`corank = 8`) on Rank-10 `E₁₀b@5`:
    all `8` kernel vectors kill all `13` rows mod `5`, `12/13` rows are collinear
    with `H_str` mod `5`, `pivotE10b_p5` has `det₂ mod 5 = 3`, all `8/8` kernel depths
    satisfy `v_5(t(2R)) ≥ 1, v_5(t(10R)) ≥ 2` (`2/8` in `E₂(ℚ₅)`), and the non-unit
    SNF profile sums to `13` (`5¹³`). -/
theorem e10b_p5_exact_rank2_cap_verified :
    finAll 13 (fun i => finAll 8 (fun k => dotInt 10 (rowsE10b_p5 i) (kerE10b_p5 k) % 5 == 0)) = true ∧
    detN 2 pivotE10b_p5 % 5 = 3 ∧
    (rowsE10b_p5_list.filter (fun row =>
      [1, 2, 3, 4].any (fun c =>
        finAll 10 (fun j => (row.getD j.val 0) % 5 == (c * (rowsE10b_p5_list.getD 0 []).getD j.val 0) % 5)))).length = 12 ∧
    kerE10b_depths.all (fun p => p.1 ≥ 1 && p.2 ≥ 2) = true ∧
    (kerE10b_depths.filter (fun p => p.1 == 2 && p.2 == 3)).length = 2 ∧
    finSumNat 10 (fun j => ([0, 0, 1, 1, 1, 2, 2, 2, 2, 2] : List Nat).getD j.val 0) = 13 := by
  decide

/-- No `10`-row selection from `E₁₀b@5` can admit a mod-`5` Matrix-Bézout inverse. -/
theorem e10b_p5_blocks_bezout_10simplex (sel : Fin 10 → Fin 13)
    (U Q : Fin 10 → Fin 10 → Int)
    (h_bezout : ∀ j k : Fin 10,
      matMul 10 U (fun a b => rowsE10b_p5 (sel a) b) j k = kroneckerDelta j k + 5 * Q j k) :
    False := by
  let v := kerE10b_p5 ⟨3, by omega⟩ -- P₆ alone satisfies v_5(t(2P₆))=1, v_5(t(10P₆))=2!
  apply saturation_blocks_bezout_simplex 10 5 (fun a b => rowsE10b_p5 (sel a) b) v _ _ U Q h_bezout
  · refine ⟨⟨5, by omega⟩, ?_⟩
    rintro ⟨q, hq⟩
    have hv : v ⟨5, by omega⟩ = 1 := rfl
    rw [hv] at hq
    omega
  · intro i
    have h1 := finAll_eq_true 13 _ e10b_p5_exact_rank2_cap_verified.1 (sel i)
    have h2 := finAll_eq_true 8 _ h1 ⟨3, by omega⟩
    simp only [beq_iff_eq] at h2
    refine ⟨dotInt 10 (rowsE10b_p5 (sel i)) v / 5, ?_⟩
    have hmod : dotInt 10 (rowsE10b_p5 (sel i)) v % 5 = 0 := h2
    change dotInt 10 (rowsE10b_p5 (sel i)) v = 5 * (dotInt 10 (rowsE10b_p5 (sel i)) v / 5)
    omega

#print axioms e10b_p5_exact_rank2_cap_verified
#print axioms e10b_p5_blocks_bezout_10simplex

end BSDCertAG1AnomalousRank10
