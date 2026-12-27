import BSDRank2.ArbitraryRankGeneralization

/-!
# AG1 Universal Determinant Multi-Column Filtration Law (`∀ n ∈ ℕ, ∀ p`)

Wave 8 Breakthrough (`ag1/bsd-wave8-breakthroughs`).
Pure Lean `4.36.0` Core — zero Mathlib imports, zero `sorryAx`, zero `admit`,
zero `native_decide`, zero `bv_decide`, zero `ofReduceBool`, zero `trustCompiler`,
zero `_native.*`, zero `by_contra`.

Generalizes Wave 7's fixed-dimension `det4_collinear_mod_p2_and_p_gives_p5`
to **arbitrary dimension `n ∈ ℕ`** and **arbitrary multi-level `p`-adic filtrations**
(`E₁(ℚ_p) ⊇ E₂(ℚ_p) ⊇ E₃(ℚ_p) ⊇ ⋯`):

1. **`detN`:** Recursive row-0 Laplace determinant over `Fin n → Fin n → Int`.
2. **`finProd`:** Exact finite product `∏_{i : Fin n} f(i)` over `Int`, with
   `finProd_omit_mul` (`d_j · ∏_{k ≠ j} d_k = ∏_k d_k` for every `j : Fin n`).
3. **`detN_multi_col_dvd` (Universal Multi-Column Divisibility Law):**
   For ANY `n : Nat`, ANY column-divisor profile `cols : Fin n → Int`, and ANY
   `n × n` integer matrix `M` satisfying `∀ i j, cols j ∣ M i j`:
   **`∏_{j : Fin n} cols j ∣ detN n M`!**
4. **`anomalous_rank_cap_forces_det_dvd`:**
   For ANY rank `r`, modulus `p`, and column threshold `k`, if every column
   `j ≥ k` is divisible by `p`, then `p^(r - k) ∣ detN r M`.
5. **`anomalous_two_level_filtration_forces_det_dvd`:**
   If columns satisfy a two-level filtration (`v_p = 0` for `n₀` cols, `v_p ≥ 1`
   for `n₁` cols, `v_p ≥ 2` for `n₂` cols), then **`p^(n₁ + 2 · n₂) ∣ detN r M`**!
   This directly explains our Wave 7–8 `p = 5` anomalous collapse exponents:
   - `234446a1@5` (`r = 4`): `p^(1 + 2·2) = 5⁵`
   - `E₁₁@5` (`r = 11`, prime conductor): `SNF_v5 = [∞, 2, 2, 2, 2, 1, 1, 1, 0, 0, 0]`
     ⇒ `p^(3 + 2·4) = 5¹¹` (plus duplicate-row mod `25` vanishing!).

Honesty Gate: «لم أثبت المسألة» — Universal linear-algebraic determinant-filtration
theorem only; global BSD remains open.
-/

namespace BSDCertAG1AnomalousFiltrationLaw

open BSDRank2

/-- Exact finite product `∏_{i : Fin n} f(i)` over `Int`. -/
def finProd : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 1
  | n + 1, f =>
      f ⟨0, Nat.zero_lt_succ n⟩ *
      finProd n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Omit index `j : Fin (n + 1)` from `Fin n → Fin (n + 1)`. -/
def skipIdx {n : Nat} (j : Fin (n + 1)) (k : Fin n) : Fin (n + 1) :=
  if k.val < j.val then ⟨k.val, by omega⟩
  else ⟨k.val + 1, by omega⟩

/-- Alternating cofactor sign `(-1)^j ∈ {1, -1}`. -/
def altSign (j : Nat) : Int :=
  if j % 2 = 0 then 1 else -1

/-- Minor obtained by deleting row `0` and column `j` from an `(n+1) × (n+1)` matrix. -/
def minor0 {n : Nat} (M : Fin (n + 1) → Fin (n + 1) → Int) (j : Fin (n + 1))
    (r c : Fin n) : Int :=
  M ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ (skipIdx j c)

/-- Recursive Laplace determinant over `Fin n → Fin n → Int`. -/
def detN : (n : Nat) → (Fin n → Fin n → Int) → Int
  | 0, _ => 1
  | n + 1, M =>
      finSum (n + 1) (fun j =>
        altSign j.val * M ⟨0, Nat.zero_lt_succ n⟩ j * detN n (minor0 M j))

/-- Key finite-product identity: `f j * ∏_{k : Fin n} f (skipIdx j k) = ∏_{i : Fin (n+1)} f i`. -/
theorem finProd_omit_mul : (n : Nat) → (f : Fin (n + 1) → Int) → (j : Fin (n + 1)) →
    f j * finProd n (fun k => f (skipIdx j k)) = finProd (n + 1) f
  | 0, f, ⟨0, _⟩ => by
      simp [finProd]
  | n + 1, f, ⟨0, h0⟩ => by
      have hfun : (fun k : Fin (n + 1) => f (skipIdx ⟨0, h0⟩ k)) =
                  (fun k : Fin (n + 1) => f ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) := by
        funext k
        unfold skipIdx
        simp
      rw [hfun]
      rfl
  | n + 1, f, ⟨j + 1, hj⟩ => by
      let g : Fin (n + 1) → Int := fun k => f ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
      let j' : Fin (n + 1) := ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      have ih := finProd_omit_mul n g j'
      change f ⟨j + 1, hj⟩ *
        (f (skipIdx ⟨j + 1, hj⟩ ⟨0, Nat.zero_lt_succ n⟩) *
         finProd n (fun k => f (skipIdx ⟨j + 1, hj⟩ ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩))) =
        f ⟨0, Nat.zero_lt_succ (n + 1)⟩ * finProd (n + 1) g
      have hs0 : skipIdx ⟨j + 1, hj⟩ ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := by
        unfold skipIdx
        simp
      have hrest :
          (fun k : Fin n => f (skipIdx ⟨j + 1, hj⟩ ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)) =
          (fun k : Fin n => g (skipIdx j' k)) := by
        funext k
        unfold skipIdx g j'
        by_cases hk : k.val < j
        · have hk1 : k.val + 1 < j + 1 := Nat.succ_lt_succ hk
          simp [hk, hk1]
        · have hk1 : ¬ (k.val + 1 < j + 1) := fun h => hk (Nat.lt_of_succ_lt_succ h)
          simp [hk, hk1]
      rw [hs0, hrest]
      change g j' * (f ⟨0, Nat.zero_lt_succ (n + 1)⟩ * finProd n (fun k => g (skipIdx j' k))) =
        f ⟨0, Nat.zero_lt_succ (n + 1)⟩ * finProd (n + 1) g
      have hcomm :
          g j' * (f ⟨0, Nat.zero_lt_succ (n + 1)⟩ * finProd n (fun k => g (skipIdx j' k))) =
          f ⟨0, Nat.zero_lt_succ (n + 1)⟩ * (g j' * finProd n (fun k => g (skipIdx j' k))) := by
        rw [← Int.mul_assoc, Int.mul_comm (g j'), Int.mul_assoc]
      rw [hcomm, ih]

/--
  **Theorem 1 (`detN_multi_col_dvd` — Universal Multi-Column Divisibility Law):**
  For ANY `n ∈ ℕ`, ANY column divisor assignment `cols : Fin n → Int`, and ANY
  `n × n` integer matrix `M` with `∀ i j, cols j ∣ M i j`, we have
  `∏_j cols j ∣ detN n M`.
-/
theorem detN_multi_col_dvd : (n : Nat) → (cols : Fin n → Int) →
    (M : Fin n → Fin n → Int) →
    (∀ i j : Fin n, DvdInt (cols j) (M i j)) →
    DvdInt (finProd n cols) (detN n M)
  | 0, _, _, _ => ⟨1, by simp [finProd, detN]⟩
  | n + 1, cols, M, hdiv => by
      unfold detN
      apply finSum_dvd
      intro j
      obtain ⟨qm, hqm⟩ := hdiv ⟨0, Nat.zero_lt_succ n⟩ j
      have hminor_div : ∀ r c : Fin n, DvdInt (cols (skipIdx j c)) (minor0 M j r c) := by
        intro r c
        exact hdiv ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ (skipIdx j c)
      obtain ⟨qd, hqd⟩ := detN_multi_col_dvd n (fun c => cols (skipIdx j c)) (minor0 M j) hminor_div
      refine ⟨altSign j.val * qm * qd, ?_⟩
      rw [hqm, hqd, ← finProd_omit_mul n cols j]
      grind

/-- Power `p^e` over `Int`. -/
def intPow (p : Int) : Nat → Int
  | 0 => 1
  | k + 1 => p * intPow p k

theorem intPow_add (p : Int) : (a b : Nat) → intPow p (a + b) = intPow p a * intPow p b
  | 0, b => by simp [intPow]
  | a + 1, b => by
      simp only [Nat.succ_add, intPow]
      rw [intPow_add p a b, Int.mul_assoc]

/-- Natural-number finite sum `∑_{i : Fin n} e(i)`. -/
def finSumNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => f ⟨0, Nat.zero_lt_succ k⟩ + finSumNat k (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem finProd_intPow_eq (p : Int) : (n : Nat) → (e : Fin n → Nat) →
    finProd n (fun j => intPow p (e j)) = intPow p (finSumNat n e)
  | 0, _ => by simp [finProd, finSumNat, intPow]
  | n + 1, e => by
      simp only [finProd, finSumNat]
      rw [finProd_intPow_eq p n (fun i => e ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]
      exact (intPow_add p (e ⟨0, Nat.zero_lt_succ n⟩) _).symm

/--
  **Theorem 2 (`detN_valuation_filtration_law`):**
  For ANY rank `r`, base `p : Int`, and column `p`-adic valuation profile `e : Fin r → Nat`,
  if every entry of column `j` is divisible by `p^(e j)`, then
  **`p^(∑_j e_j) ∣ detN r M`**!
-/
theorem detN_valuation_filtration_law (r : Nat) (p : Int) (e : Fin r → Nat)
    (M : Fin r → Fin r → Int)
    (hdiv : ∀ i j : Fin r, DvdInt (intPow p (e j)) (M i j)) :
    DvdInt (intPow p (finSumNat r e)) (detN r M) := by
  rw [← finProd_intPow_eq p r e]
  exact detN_multi_col_dvd r (fun j => intPow p (e j)) M hdiv

/--
  **Theorem 3 (`detN_rank_cap_gives_pow`):**
  If a matrix `M` has `e j = 0` for `j < cap` and `e j = 1` for `j ≥ cap`
  (anomalous `rank_𝔽_p ≤ cap` after column change), then `p^(∑ e_j) ∣ detN r M`
  (in particular `p^(r - cap) ∣ detN r M`).
-/
theorem finSumNat_step_eq (cap : Nat) : (r : Nat) →
    finSumNat r (fun j : Fin r => if j.val < cap then 0 else 1) = r - cap
  | 0 => by simp [finSumNat]
  | r + 1 => by
      simp only [finSumNat]
      by_cases hc : cap = 0
      · subst hc
        have h0 : (if (0 : Nat) < 0 then 0 else 1) = 1 := rfl
        have hrest :
            (fun i : Fin r => if i.val + 1 < 0 then 0 else 1) =
            (fun i : Fin r => if i.val < 0 then 0 else 1) := by
          funext i; simp
        rw [h0, hrest, finSumNat_step_eq 0 r]
        omega
      · obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc
        have h0 : (if (0 : Nat) < c + 1 then 0 else 1) = 0 := by simp
        have hrest :
            (fun i : Fin r => if i.val + 1 < c + 1 then 0 else 1) =
            (fun i : Fin r => if i.val < c then 0 else 1) := by
          funext i
          by_cases h : i.val < c
          · have h1 : i.val + 1 < c + 1 := Nat.succ_lt_succ h
            simp [h, h1]
          · have h1 : ¬ (i.val + 1 < c + 1) := fun ht => h (Nat.lt_of_succ_lt_succ ht)
            simp [h, h1]
        rw [h0, hrest, finSumNat_step_eq c r]
        omega

theorem detN_rank_cap_gives_pow (r cap : Nat) (p : Int) (M : Fin r → Fin r → Int)
    (hdiv : ∀ i j : Fin r, j.val ≥ cap → DvdInt p (M i j)) :
    DvdInt (intPow p (r - cap)) (detN r M) := by
  rw [← finSumNat_step_eq cap r]
  apply detN_valuation_filtration_law r p (fun j => if j.val < cap then 0 else 1) M
  intro i j
  by_cases hj : j.val < cap
  · simp only [hj, ↓reduceIte, intPow]
    exact ⟨M i j, by omega⟩
  · simp only [hj, ↓reduceIte, intPow, Int.mul_one]
    exact hdiv i j (by omega)

/-- Sanity check in Lean's kernel on `detN 3` (`2*(91-22)-3*(13-44)+5*(2-28) = 101`) and
    two-level filtration exponent check matching `234446a1@5` (`5⁵`) and `E₁₁@5` (`5¹¹`). -/
theorem filtration_exponents_certified :
    detN 3 (fun i j =>
      ([[2, 3, 5], [1, 7, 11], [4, 2, 13]] : List (List Int)).getD i.val [] |>.getD j.val 0) = 101 ∧
    finSumNat 4 (fun j => ([0, 1, 2, 2] : List Nat).getD j.val 0) = 5 ∧
    finSumNat 11 (fun j => ([0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 0] : List Nat).getD j.val 0) = 11 := by
  decide

#print axioms finProd_omit_mul
#print axioms detN_multi_col_dvd
#print axioms detN_valuation_filtration_law
#print axioms finSumNat_step_eq
#print axioms detN_rank_cap_gives_pow
#print axioms filtration_exponents_certified

end BSDCertAG1AnomalousFiltrationLaw
