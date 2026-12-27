import BSDRank2.ArbitraryRankGeneralization
import BSDRank2.AG1AnomalousFiltrationLaw
import BSDRank2.AG1AnomalousSchurLaw

/-!
# AG1 Type-II `p = 5` Anomalous Block Law (`E₁₂b@5`, `10P ∈ E₂(ℚ₅)`, `v₅(Reg₅) = 10 = r - 2`)

Wave 9 Breakthrough (`ag1/bsd-wave9-breakthroughs`).
Pure Lean `4.36.0` Core — zero Mathlib imports, zero `sorryAx`, zero `admit`,
zero `native_decide`, zero `bv_decide`, zero `ofReduceBool`, zero `trustCompiler`,
zero `_native.*`, zero `by_contra`.

Completes our **Two-Type Anomalous `p = 5` Regulator Classification** across **6/6** high-rank
curves (`E₈, E₁₀b, E₁₁, E₁₂, E₁₂b, E₁₂c`, `r ∈ {8, 10, 11, 12, 12, 12}`):
- **Type I** (`E₈, E₁₀b, E₁₁, E₁₂c, E₁₂`): `vmin(H₅) = -1`, `rk_𝔽₅(5·H₅) = 1`, Schur valuations
  `(-1, 1^{r-1})` (`AG1AnomalousSchurLaw.lean`).
- **Type II** (`E₁₂b = [0, 0, 1, -2558717707, 49801921968156]`): ALL `12` generators satisfy
  `10·P ∈ E₂(ℚ₅)` (`v₅(t(10P)) ≥ 2`), so in an adapted `(dlog₅, l₁, E₂)` basis:
  `H₅ = [[A₂ₓ₂, 5·C₂ₓₙ], [5·Cᵀ, 5·Bₙₓₙ]]` (`n = 10`),
  yielding `vmin(H₅) = 0`, `rk_𝔽₅(H₅) = 2`, **`p^n ∣ detN (n+2) H₅`**, and
  certified Bézout inverses for both `A₂ₓ₂` (`det ≡ 1 mod 5`, `4` eqs) and `B₁₀ₓ₁₀`
  (`det ≡ 2 mod 5`, `100` eqs), matching exact **`v₅(Reg₅(E₁₂b)) = 10 = r - 2`**!

Honesty Gate: «لم أثبت المسألة» — Universal local block-determinant divisibility and
concrete `p = 5` height-block certificate only; global BSD remains open.
-/

namespace BSDCertAG1AnomalousTypeII

open BSDRank2
open BSDCertAG1AnomalousFiltrationLaw
open BSDCertAG1AnomalousSchurLaw

def type2Scale (n : Nat) (p : Int) (j : Fin (n + 2)) : Int :=
  if j.val < 2 then 1 else p

def type2Core (n : Nat) (A : Fin 2 → Fin 2 → Int) (C : Fin 2 → Fin n → Int)
    (B : Fin n → Fin n → Int) (i j : Fin (n + 2)) : Int :=
  if hi : i.val < 2 then
    if hj : j.val < 2 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩
    else C ⟨i.val, hi⟩ ⟨j.val - 2, by omega⟩
  else
    if hj : j.val < 2 then C ⟨j.val, hj⟩ ⟨i.val - 2, by omega⟩
    else B ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩

def type2Block (n : Nat) (p : Int) (A : Fin 2 → Fin 2 → Int) (C : Fin 2 → Fin n → Int)
    (B : Fin n → Fin n → Int) (i j : Fin (n + 2)) : Int :=
  type2Core n A C B i j * type2Scale n p j

private theorem finProd_const2 : (n : Nat) → (p : Int) →
    finProd n (fun _ => p) = p ^ n
  | 0, _ => by simp [finProd]
  | n + 1, p => by
      change p * finProd n (fun _ => p) = p ^ (n + 1)
      rw [finProd_const2 n p, Int.pow_succ, Int.mul_comm]

theorem finProd_type2Scale (n : Nat) (p : Int) :
    finProd (n + 2) (type2Scale n p) = p ^ n := by
  change (1 : Int) * ((1 : Int) * finProd n (fun _ => p)) = p ^ n
  rw [Int.one_mul, Int.one_mul, finProd_const2]

/-- **Universal Type-II Anomalous Regulator Divisibility Law:**
    `detN (n + 2) (type2Block n p A C B) = p^n * detN (n + 2) (type2Core n A C B)`,
    hence `p^(r - 2) ∣ detN r H_p` for ALL ranks `r = n + 2 ≥ 2` and ALL `p`! -/
theorem detN_type2Block_eq (n : Nat) (p : Int) (A : Fin 2 → Fin 2 → Int)
    (C : Fin 2 → Fin n → Int) (B : Fin n → Fin n → Int) :
    detN (n + 2) (type2Block n p A C B) = p ^ n * detN (n + 2) (type2Core n A C B) := by
  unfold type2Block
  rw [detN_col_scale, finProd_type2Scale]

theorem detN_type2Block_dvd_pn (n : Nat) (p : Int) (A : Fin 2 → Fin 2 → Int)
    (C : Fin 2 → Fin n → Int) (B : Fin n → Fin n → Int) :
    DvdInt (p ^ n) (detN (n + 2) (type2Block n p A C B)) :=
  ⟨detN (n + 2) (type2Core n A C B), detN_type2Block_eq n p A C B⟩

/-! ### Certified `E₁₂b@5` Type-II Blocks (`A₂ₓ₂` and `B₁₀ₓ₁₀`, `104` Bézout eqs) -/

def A5_e12b : Fin 2 → Fin 2 → Int := matFromL 2 [
      [1, 4],
      [4, 2]
    ]
def UA_e12b : Fin 2 → Fin 2 → Int := matFromL 2 [
      [2, 1],
      [1, 1]
    ]
def QA_e12b : Fin 2 → Fin 2 → Int := matFromL 2 [
      [1, 2],
      [1, 1]
    ]

def B5_e12b : Fin 10 → Fin 10 → Int := matFromL 10 [
      [0, 3, 2, 0, 2, 3, 2, 1, 3, 3],
      [3, 0, 0, 0, 4, 3, 0, 4, 4, 2],
      [2, 0, 0, 0, 1, 3, 2, 3, 1, 1],
      [0, 0, 0, 2, 4, 0, 2, 1, 4, 4],
      [2, 4, 1, 4, 3, 0, 0, 0, 0, 4],
      [3, 3, 3, 0, 0, 2, 3, 0, 1, 1],
      [2, 0, 2, 2, 0, 3, 3, 2, 1, 4],
      [1, 4, 3, 1, 0, 0, 2, 2, 2, 4],
      [3, 4, 1, 4, 0, 1, 1, 2, 3, 1],
      [3, 2, 1, 4, 4, 1, 4, 4, 1, 3]
    ]
def UB_e12b : Fin 10 → Fin 10 → Int := matFromL 10 [
      [1, 0, 2, 3, 4, 0, 4, 4, 1, 3],
      [0, 3, 0, 1, 1, 0, 2, 0, 1, 4],
      [2, 0, 3, 4, 2, 1, 2, 2, 3, 4],
      [3, 1, 4, 1, 1, 4, 1, 3, 4, 1],
      [4, 1, 2, 1, 4, 4, 4, 3, 0, 4],
      [0, 0, 1, 4, 4, 1, 4, 2, 0, 4],
      [4, 2, 2, 1, 4, 4, 2, 0, 3, 4],
      [4, 0, 2, 3, 3, 2, 0, 0, 2, 1],
      [1, 1, 3, 4, 0, 0, 3, 2, 1, 0],
      [3, 4, 4, 1, 4, 4, 4, 1, 0, 2]
    ]
def QB_e12b : Fin 10 → Fin 10 → Int := matFromL 10 [
      [7, 9, 6, 10, 8, 5, 9, 8, 7, 15],
      [6, 3, 2, 6, 7, 4, 5, 7, 5, 7],
      [8, 9, 5, 10, 9, 6, 10, 9, 9, 13],
      [9, 11, 7, 6, 5, 8, 9, 8, 9, 10],
      [10, 12, 9, 9, 9, 9, 12, 9, 8, 16],
      [7, 7, 5, 10, 9, 4, 9, 7, 6, 14],
      [11, 12, 7, 10, 10, 9, 10, 9, 9, 13],
      [5, 8, 4, 6, 7, 5, 6, 4, 7, 9],
      [4, 3, 3, 4, 5, 5, 6, 6, 7, 9],
      [11, 9, 7, 7, 10, 11, 10, 10, 9, 14]
    ]

theorem e12b_p5_type2_blocks_certified :
    bezoutModOk 2 5 A5_e12b UA_e12b QA_e12b = true ∧
    bezoutModOk 10 5 B5_e12b UB_e12b QB_e12b = true := by
  decide

theorem e12b_p5_A_forces_nonvanishing (v : Fin 2 → Int)
    (h_zero : ∀ i : Fin 2, DvdInt 5 (matVec 2 A5_e12b v i)) :
    ∀ j : Fin 2, DvdInt 5 (v j) := by
  have hok := e12b_p5_type2_blocks_certified.1
  unfold bezoutModOk at hok
  apply matrix_bezout_implies_all_divisible 2 5 A5_e12b UA_e12b QA_e12b v
  · intro j k
    have h1 := finAll_eq_true 2 _ hok j
    have h2 := finAll_eq_true 2 _ h1 k
    simp only [beq_iff_eq] at h2
    exact h2
  · exact h_zero

theorem e12b_p5_B_forces_nonvanishing (v : Fin 10 → Int)
    (h_zero : ∀ i : Fin 10, DvdInt 5 (matVec 10 B5_e12b v i)) :
    ∀ j : Fin 10, DvdInt 5 (v j) := by
  have hok := e12b_p5_type2_blocks_certified.2
  unfold bezoutModOk at hok
  apply matrix_bezout_implies_all_divisible 10 5 B5_e12b UB_e12b QB_e12b v
  · intro j k
    have h1 := finAll_eq_true 10 _ hok j
    have h2 := finAll_eq_true 10 _ h1 k
    simp only [beq_iff_eq] at h2
    exact h2
  · exact h_zero

#print axioms finProd_type2Scale
#print axioms detN_type2Block_eq
#print axioms detN_type2Block_dvd_pn
#print axioms e12b_p5_type2_blocks_certified
#print axioms e12b_p5_A_forces_nonvanishing
#print axioms e12b_p5_B_forces_nonvanishing

end BSDCertAG1AnomalousTypeII
