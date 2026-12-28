/-!
# Wave 6 Simplification: Universal Arbitrary-`(k, n)` Anomalous Block-Scaling Determinant Law (`detN_block_scale_dvd`)

Standalone **pure Lean `4.36.0` Core** formalization — zero imports, zero Mathlib,
zero `sorryAx`, zero `admit`, zero `native_decide`, zero `bv_decide`,
zero `ofReduceBool`, zero `trustCompiler`, zero `_native.*`, zero `by_contra`.

Unifies the duplicated Type-I (`k = 1`, two-sided `D · M · D` in `AG1AnomalousSchurLaw.lean`)
and Type-II (`k = 2`, one-sided `M · D` in `AG1AnomalousTypeII.lean`) anomalous regulator
divisibility proofs from `ag1/bsd-wave9-breakthroughs` into a single arbitrary-`(k, n)`
kernel theorem over `ℤ`:
1. **`finProd_blockScale`:** `finProd (k + n) (blockScale k n p) = p ^ n`
   where `blockScale k n p j := if j.val < k then 1 else p`.
2. **`detN_row_scale` & `detN_col_scale`:** exact multilinearity of Laplace-expanded
   `detN : (r : Nat) → (Fin r → Fin r → Int) → Int` under arbitrary diagonal scalings `d : Fin r → Int`.
3. **`detN_block_scale_right_dvd` (One-Sided / Type-II Unification):**
   `p ^ n ∣ detN (k + n) (fun i j => M i j * blockScale k n p j)` for ALL `k, n : Nat` and `p : Int`
   (specializes at `k = 2` to `p ^ (r - 2) ∣ detN r H_p`).
4. **`detN_block_scale_symm_dvd` (Two-Sided / Type-I Unification):**
   `p ^ (2 * n) ∣ detN (k + n) (fun i j => blockScale k n p i * M i j * blockScale k n p j)`
   for ALL `k, n : Nat` and `p : Int` (specializes at `k = 1` to `p ^ (2 * (r - 1)) ∣ detN r (p · H_p)`).

Honesty Gate: «لم أثبت المسألة» — Universal pure-Core algebraic block-determinant
factorization only; global Strong BSD remains open.
-/

namespace BSDCertAnomalousBlockScale

/-! ### 1. Finite Sums, Products, and Laplace Determinant (Zero Imports) -/

def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + finSum n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

def finProd : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 1
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ * finProd n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

def altSign (j : Nat) : Int :=
  if j % 2 == 0 then 1 else -1

def skipIdx {n : Nat} (j : Fin (n + 1)) (c : Fin n) : Fin (n + 1) :=
  if h : c.val < j.val then ⟨c.val, by omega⟩
  else ⟨c.val + 1, by omega⟩

def minor0 {n : Nat} (M : Fin (n + 1) → Fin (n + 1) → Int) (j : Fin (n + 1))
    (a c : Fin n) : Int :=
  M ⟨a.val + 1, Nat.succ_lt_succ a.isLt⟩ (skipIdx j c)

def detN : (r : Nat) → (Fin r → Fin r → Int) → Int
  | 0, _ => 1
  | n + 1, M =>
      finSum (n + 1) (fun j =>
        altSign j.val * M ⟨0, Nat.zero_lt_succ n⟩ j * detN n (minor0 M j))

def blockScale (k n : Nat) (p : Int) (j : Fin (k + n)) : Int :=
  if j.val < k then 1 else p

/-! ### 2. Helper Lemmas for `finSum` and `finProd` -/

private theorem finSum_congr : (n : Nat) → (f g : Fin n → Int) →
    (∀ i, f i = g i) → finSum n f = finSum n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      change f ⟨0, Nat.zero_lt_succ n⟩ + finSum n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
             g ⟨0, Nat.zero_lt_succ n⟩ + finSum n (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      rw [h ⟨0, Nat.zero_lt_succ n⟩]
      congr 1
      exact finSum_congr n _ _ (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

private theorem finSum_mul_left : (n : Nat) → (a : Int) → (f : Fin n → Int) →
    finSum n (fun i => a * f i) = a * finSum n f
  | 0, a, _ => by simp [finSum]
  | n + 1, a, f => by
      change a * f ⟨0, Nat.zero_lt_succ n⟩ +
             finSum n (fun i => a * f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
             a * (f ⟨0, Nat.zero_lt_succ n⟩ +
                  finSum n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
      rw [finSum_mul_left n a, Int.mul_add]

private theorem finProd_congr : (n : Nat) → (f g : Fin n → Int) →
    (∀ i, f i = g i) → finProd n f = finProd n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      change f ⟨0, Nat.zero_lt_succ n⟩ * finProd n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
             g ⟨0, Nat.zero_lt_succ n⟩ * finProd n (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      rw [h ⟨0, Nat.zero_lt_succ n⟩]
      congr 1
      exact finProd_congr n _ _ (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

private theorem finProd_const : (n : Nat) → (p : Int) →
    finProd n (fun _ => p) = p ^ n
  | 0, _ => by simp [finProd]
  | n + 1, p => by
      change p * finProd n (fun _ => p) = p ^ (n + 1)
      rw [finProd_const n p, Int.pow_succ, Int.mul_comm]

private theorem finProd_skipIdx : (n : Nat) → (d : Fin (n + 1) → Int) → (j : Fin (n + 1)) →
    d j * finProd n (fun c => d (skipIdx j c)) = finProd (n + 1) d
  | 0, d, j => by
      have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hj
      simp [finProd]
  | n + 1, d, j => by
      by_cases h0 : j.val = 0
      · have hj : j = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := Fin.ext h0
        subst hj
        change d ⟨0, Nat.zero_lt_succ (n + 1)⟩ *
               finProd (n + 1) (fun c => d (skipIdx ⟨0, Nat.zero_lt_succ (n + 1)⟩ c)) =
               d ⟨0, Nat.zero_lt_succ (n + 1)⟩ *
               finProd (n + 1) (fun c => d ⟨c.val + 1, Nat.succ_lt_succ c.isLt⟩)
        congr 1
      · let j' : Fin (n + 1) := ⟨j.val - 1, by omega⟩
        let dTail : Fin (n + 1) → Int := fun i => d ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        have hdj : d j = dTail j' := by
          dsimp [dTail, j']
          congr 1
          exact Fin.ext (by dsimp only; omega)
        have hskip0 : skipIdx j ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := by
          apply Fin.ext
          have hpos : 0 < j.val := by omega
          simp [skipIdx, hpos]
        have hskipSucc : ∀ c : Fin n,
            d (skipIdx j ⟨c.val + 1, Nat.succ_lt_succ c.isLt⟩) = dTail (skipIdx j' c) := by
          intro c
          dsimp [dTail, skipIdx, j']
          by_cases hc : c.val + 1 < j.val
          · have hc' : c.val < j.val - 1 := by omega
            simp [hc, hc']
          · have hc' : ¬ (c.val < j.val - 1) := by omega
            simp [hc, hc']
        change d j * (d (skipIdx j ⟨0, Nat.zero_lt_succ n⟩) *
               finProd n (fun c => d (skipIdx j ⟨c.val + 1, Nat.succ_lt_succ c.isLt⟩))) =
               d ⟨0, Nat.zero_lt_succ (n + 1)⟩ * finProd (n + 1) dTail
        rw [hskip0]
        rw [finProd_congr n _ (fun c => dTail (skipIdx j' c)) hskipSucc]
        rw [hdj, ← Int.mul_assoc, Int.mul_comm (dTail j') (d ⟨0, Nat.zero_lt_succ (n + 1)⟩), Int.mul_assoc]
        congr 1
        exact finProd_skipIdx n dTail j'

private theorem finProd_ones : (k : Nat) → finProd k (fun _ => (1 : Int)) = 1
  | 0 => rfl
  | k + 1 => by
      change (1 : Int) * finProd k (fun _ => (1 : Int)) = 1
      rw [Int.one_mul, finProd_ones k]

private theorem finProd_snoc : (m : Nat) → (f : Fin (m + 1) → Int) →
    finProd (m + 1) f = finProd m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) * f ⟨m, Nat.lt_succ_self m⟩
  | 0, f => by
      change f ⟨0, Nat.zero_lt_succ 0⟩ * 1 = 1 * f ⟨0, Nat.zero_lt_succ 0⟩
      rw [Int.mul_one, Int.one_mul]
  | m + 1, f => by
      change f ⟨0, Nat.zero_lt_succ (m + 1)⟩ * finProd (m + 1) (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
             (f ⟨0, Nat.zero_lt_succ (m + 1)⟩ * finProd m (fun i => f ⟨i.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt i.isLt)⟩)) *
             f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
      rw [finProd_snoc m (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩), Int.mul_assoc]

/-- **Universal Block-Scale Product:**
    `finProd (k + n) (blockScale k n p) = p ^ n` for ALL `k, n : Nat` and `p : Int`
    (definitionally inductive on `n`, zero casts). -/
theorem finProd_blockScale (k : Nat) : (n : Nat) → (p : Int) →
    finProd (k + n) (blockScale k n p) = p ^ n
  | 0, p => by
      have h : finProd k (blockScale k 0 p) = 1 := by
        rw [finProd_congr k (blockScale k 0 p) (fun _ => 1) (fun i => by simp [blockScale, i.isLt])]
        exact finProd_ones k
      simpa using h
  | n + 1, p => by
      change finProd ((k + n) + 1) (blockScale k (n + 1) p) = p ^ (n + 1)
      rw [finProd_snoc (k + n) (blockScale k (n + 1) p)]
      have hlast : blockScale k (n + 1) p ⟨k + n, Nat.lt_succ_self (k + n)⟩ = p := by
        have hnot : ¬ (k + n < k) := by omega
        simp [blockScale, hnot]
      have hinit : finProd (k + n) (fun i => blockScale k (n + 1) p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          finProd (k + n) (blockScale k n p) := by
        apply finProd_congr
        intro i
        rfl
      rw [hlast, hinit, finProd_blockScale k n p, Int.pow_succ]

/-! ### 3. Universal Row & Column Determinant Scaling -/

theorem detN_row_scale : (r : Nat) → (d : Fin r → Int) → (M : Fin r → Fin r → Int) →
    detN r (fun i j => d i * M i j) = finProd r d * detN r M
  | 0, _, _ => by simp [detN, finProd]
  | n + 1, d, M => by
      let dTail : Fin n → Int := fun i => d ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      change finSum (n + 1) (fun j =>
               altSign j.val * (d ⟨0, Nat.zero_lt_succ n⟩ * M ⟨0, Nat.zero_lt_succ n⟩ j) *
               detN n (fun a c => dTail a * minor0 M j a c)) =
             (d ⟨0, Nat.zero_lt_succ n⟩ * finProd n dTail) *
             finSum (n + 1) (fun j =>
               altSign j.val * M ⟨0, Nat.zero_lt_succ n⟩ j * detN n (minor0 M j))
      rw [← finSum_mul_left]
      apply finSum_congr
      intro j
      rw [detN_row_scale n dTail (minor0 M j)]
      grind

theorem detN_col_scale : (r : Nat) → (d : Fin r → Int) → (M : Fin r → Fin r → Int) →
    detN r (fun i j => M i j * d j) = finProd r d * detN r M
  | 0, _, _ => by simp [detN, finProd]
  | n + 1, d, M => by
      change finSum (n + 1) (fun j =>
               altSign j.val * (M ⟨0, Nat.zero_lt_succ n⟩ j * d j) *
               detN n (fun a c => minor0 M j a c * d (skipIdx j c))) =
             finProd (n + 1) d *
             finSum (n + 1) (fun j =>
               altSign j.val * M ⟨0, Nat.zero_lt_succ n⟩ j * detN n (minor0 M j))
      rw [← finSum_mul_left]
      apply finSum_congr
      intro j
      rw [detN_col_scale n (fun c => d (skipIdx j c)) (minor0 M j)]
      have hskip := finProd_skipIdx n d j
      grind

/-! ### 4. Unified Arbitrary-`(k, n)` Anomalous Block-Scaling Laws (Type I & Type II) -/

/-- **Universal One-Sided Block Scaling (`detN (k + n) (M · D) = p^n · detN (k + n) M`):** -/
theorem detN_block_scale_right_eq (k n : Nat) (p : Int)
    (M : Fin (k + n) → Fin (k + n) → Int) :
    detN (k + n) (fun i j => M i j * blockScale k n p j) = p ^ n * detN (k + n) M := by
  rw [detN_col_scale, finProd_blockScale]

/-- **Universal One-Sided Block Divisibility (`p^n ∣ detN (k + n) (M · D)`):** -/
theorem detN_block_scale_right_dvd (k n : Nat) (p : Int)
    (M : Fin (k + n) → Fin (k + n) → Int) :
    (p ^ n) ∣ detN (k + n) (fun i j => M i j * blockScale k n p j) :=
  ⟨detN (k + n) M, detN_block_scale_right_eq k n p M⟩

/-- **Universal Two-Sided Symmetric Block Scaling (`detN (k + n) (D · M · D) = p^(2n) · detN (k + n) M`):** -/
theorem detN_block_scale_symm_eq (k n : Nat) (p : Int)
    (M : Fin (k + n) → Fin (k + n) → Int) :
    detN (k + n) (fun i j => blockScale k n p i * M i j * blockScale k n p j) =
      p ^ (2 * n) * detN (k + n) M := by
  rw [detN_col_scale, detN_row_scale, finProd_blockScale, ← Int.mul_assoc]
  have hpow : p ^ n * p ^ n = p ^ (2 * n) := by
    rw [← Int.pow_add]
    have h2 : n + n = 2 * n := by omega
    rw [h2]
  rw [hpow]

/-- **Universal Two-Sided Block Divisibility (`p^(2n) ∣ detN (k + n) (D · M · D)`):** -/
theorem detN_block_scale_symm_dvd (k n : Nat) (p : Int)
    (M : Fin (k + n) → Fin (k + n) → Int) :
    (p ^ (2 * n)) ∣ detN (k + n) (fun i j => blockScale k n p i * M i j * blockScale k n p j) :=
  ⟨detN (k + n) M, detN_block_scale_symm_eq k n p M⟩

/-- **Type-I Specialization (`k = 1`, `r = n + 1`):** `p^(2n) ∣ detN (1 + n) (D · M · D)`. -/
theorem detN_typeI_anomalous_dvd (n : Nat) (p : Int)
    (M : Fin (1 + n) → Fin (1 + n) → Int) :
    (p ^ (2 * n)) ∣ detN (1 + n) (fun i j => blockScale 1 n p i * M i j * blockScale 1 n p j) :=
  detN_block_scale_symm_dvd 1 n p M

/-- **Type-II Specialization (`k = 2`, `r = n + 2`):** `p^n ∣ detN (2 + n) (M · D)`. -/
theorem detN_typeII_anomalous_dvd (n : Nat) (p : Int)
    (M : Fin (2 + n) → Fin (2 + n) → Int) :
    (p ^ n) ∣ detN (2 + n) (fun i j => M i j * blockScale 2 n p j) :=
  detN_block_scale_right_dvd 2 n p M

#print axioms finProd_blockScale
#print axioms detN_row_scale
#print axioms detN_col_scale
#print axioms detN_block_scale_right_eq
#print axioms detN_block_scale_right_dvd
#print axioms detN_block_scale_symm_eq
#print axioms detN_block_scale_symm_dvd
#print axioms detN_typeI_anomalous_dvd
#print axioms detN_typeII_anomalous_dvd

end BSDCertAnomalousBlockScale
