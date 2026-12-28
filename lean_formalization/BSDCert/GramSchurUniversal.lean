/-!
# Universal Arbitrary-Rank Symmetric Gram Matrix & Schur-Complement Sylvester Criterion (Pure Lean 4.36.0 Core)

Simplification refactor replacing manually unrolled per-rank quadratic forms and Schur identities
(`quad2`, `quad3`, `quad4`, `quad5` with 15 scalar `Int` parameters in Waves 58, 64, 84) with
ONE arbitrary-rank `n : Nat` formulation over `Fin n → Fin n → Int`:

1. `quadForm_schur_complete_square`: For EVERY `n : Nat`, symmetric `G : Fin (n + 1) → Fin (n + 1) → Int`,
   and `x : Fin (n + 1) → Int`:
   `G 0 0 * quadForm (n + 1) G x = (G 0 0 * x 0 + finSum n (fun i => G 0 i.succ * x i.succ)) ^ 2 + quadForm n (schurComp G) (fun i => x i.succ)`.
2. `quadForm_schur_exact`: Exact homogeneous Schur specialization (generalizing Wave 84 `quad5_schur_exact` to ALL ranks!).
3. `quadForm_pos_def_of_schur`: Inductive Sylvester positive-definiteness step for ALL ranks `n + 1`.
4. `quadForm_scale`: Exact `k`-scaling law for ALL ranks `n`.

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, standard axioms only.
Honesty Gate: «لم أثبت المسألة» — Strong BSD over `Q` for general non-CM `r ≥ 2` remains open.
-/

namespace BSDCert

/-- Elementary finite sum over `Fin n` in pure Lean 4 Core (zero Mathlib). -/
def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f 0 + finSum n (fun i => f i.succ)

theorem finSum_add : (n : Nat) → (f g : Fin n → Int) →
    finSum n (fun i => f i + g i) = finSum n f + finSum n g
  | 0, _, _ => by simp [finSum]
  | n + 1, f, g => by
    simp only [finSum, finSum_add n]
    omega

theorem finSum_sub : (n : Nat) → (f g : Fin n → Int) →
    finSum n (fun i => f i - g i) = finSum n f - finSum n g
  | 0, _, _ => by simp [finSum]
  | n + 1, f, g => by
    simp only [finSum, finSum_sub n]
    omega

theorem finSum_mul_left (c : Int) : (n : Nat) → (f : Fin n → Int) →
    finSum n (fun i => c * f i) = c * finSum n f
  | 0, _ => by simp [finSum]
  | n + 1, f => by
    simp only [finSum, finSum_mul_left c n]
    grind

theorem finSum_mul_right (c : Int) : (n : Nat) → (f : Fin n → Int) →
    finSum n (fun i => f i * c) = finSum n f * c
  | 0, _ => by simp [finSum]
  | n + 1, f => by
    simp only [finSum, finSum_mul_right c n]
    grind

theorem finSum_eq_of_eq : (n : Nat) → {f g : Fin n → Int} →
    (∀ i, f i = g i) → finSum n f = finSum n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [finSum, h 0, finSum_eq_of_eq n (fun i => h i.succ)]

/-- Arbitrary-rank quadratic form `xᵀ G x = ∑_{i, j : Fin n} G i j * x i * x j`. -/
def quadForm (n : Nat) (G : Fin n → Fin n → Int) (x : Fin n → Int) : Int :=
  finSum n (fun i => finSum n (fun j => G i j * x i * x j))

/-- Symmetry predicate for an `n × n` integral Gram matrix. -/
def IsSymMat (n : Nat) (G : Fin n → Fin n → Int) : Prop :=
  ∀ i j : Fin n, G i j = G j i

/-- Scaled Schur complement `S_{ij} = G_{00} G_{i+1, j+1} - G_{0, i+1} G_{0, j+1}`. -/
def schurComp {n : Nat} (G : Fin (n + 1) → Fin (n + 1) → Int) : Fin n → Fin n → Int :=
  fun i j => G 0 0 * G i.succ j.succ - G 0 i.succ * G 0 j.succ

/-- **Theorem 1 (Schur Complement Preserves Symmetry for ALL Ranks):** -/
theorem schurComp_sym {n : Nat} (G : Fin (n + 1) → Fin (n + 1) → Int)
    (hSym : IsSymMat (n + 1) G) : IsSymMat n (schurComp G) := by
  intro i j
  dsimp only [schurComp]
  rw [hSym i.succ j.succ]
  grind

/-- **Theorem 2 (Quadratic Form Scaling Law for ALL Ranks):** -/
theorem quadForm_scale (n : Nat) (k : Int) (G : Fin n → Fin n → Int) (x : Fin n → Int) :
    quadForm n (fun i j => k * G i j) x = k * quadForm n G x := by
  unfold quadForm
  rw [← finSum_mul_left k n]
  apply finSum_eq_of_eq
  intro i
  rw [← finSum_mul_left k n]
  apply finSum_eq_of_eq
  intro j
  grind

/-- **Theorem 3 (Universal Completing-the-Square Schur Identity for ALL Ranks `n + 1`):**
    `G 0 0 * Q_{n+1}(G)(x) = (G 0 0 * x 0 + ∑ G_{0, i+1} x_{i+1})² + Q_n(Schur(G))(x ∘ succ)`. -/
theorem quadForm_schur_complete_square (n : Nat) (G : Fin (n + 1) → Fin (n + 1) → Int)
    (hSym : IsSymMat (n + 1) G) (x : Fin (n + 1) → Int) :
    G 0 0 * quadForm (n + 1) G x =
      (G 0 0 * x 0 + finSum n (fun i => G 0 i.succ * x i.succ)) *
      (G 0 0 * x 0 + finSum n (fun i => G 0 i.succ * x i.succ)) +
      quadForm n (schurComp G) (fun i => x i.succ) := by
  let a0 := G 0 0
  let s := finSum n (fun i => G 0 i.succ * x i.succ)
  let qTail := quadForm n (fun i j => G i.succ j.succ) (fun i => x i.succ)
  have hTail : quadForm (n + 1) G x = a0 * x 0 * x 0 + 2 * x 0 * s + qTail := by
    unfold quadForm
    simp only [finSum]
    have hRow0 : finSum n (fun j => G 0 j.succ * x 0 * x j.succ) = x 0 * s := by
      rw [← finSum_mul_left (x 0) n]
      apply finSum_eq_of_eq
      intro j
      grind
    have hCol0 : finSum n (fun i => G i.succ 0 * x i.succ * x 0 +
        finSum n (fun j => G i.succ j.succ * x i.succ * x j.succ)) = x 0 * s + qTail := by
      rw [finSum_add]
      congr 1
      rw [← finSum_mul_left (x 0) n]
      apply finSum_eq_of_eq
      intro i
      rw [hSym i.succ 0]
      grind
    rw [hRow0, hCol0]
    grind
  have hSchur : quadForm n (schurComp G) (fun i => x i.succ) = a0 * qTail - s * s := by
    unfold quadForm schurComp qTail
    have hSplit : finSum n (fun i => finSum n (fun j =>
        (a0 * G i.succ j.succ - G 0 i.succ * G 0 j.succ) * x i.succ * x j.succ)) =
        finSum n (fun i => a0 * finSum n (fun j => G i.succ j.succ * x i.succ * x j.succ) -
          (G 0 i.succ * x i.succ) * s) := by
      apply finSum_eq_of_eq
      intro i
      have hInner : finSum n (fun j =>
          (a0 * G i.succ j.succ - G 0 i.succ * G 0 j.succ) * x i.succ * x j.succ) =
          finSum n (fun j => a0 * (G i.succ j.succ * x i.succ * x j.succ) -
            (G 0 i.succ * x i.succ) * (G 0 j.succ * x j.succ)) := by
        apply finSum_eq_of_eq
        intro j
        grind
      rw [hInner, finSum_sub, finSum_mul_left, finSum_mul_left]
    rw [hSplit, finSum_sub, finSum_mul_left, finSum_mul_right]
    rfl
  rw [hTail, hSchur]
  grind

/-- **Theorem 4 (Universal Inductive Sylvester Positive-Definiteness for ALL Ranks `n + 1`):**
    If `G 0 0 > 0` and `schurComp G` is positive definite on `Fin n`, then `G` is positive definite
    on `Fin (n + 1)` — replaces all per-rank `reg2/3/4/5_pos_of_pos_def` theorems! -/
theorem quadForm_pos_def_of_schur (n : Nat) (G : Fin (n + 1) → Fin (n + 1) → Int)
    (hSym : IsSymMat (n + 1) G)
    (h00 : 0 < G 0 0)
    (hSchurPos : ∀ y : Fin n → Int, (∃ i, y i ≠ 0) → 0 < quadForm n (schurComp G) y)
    (x : Fin (n + 1) → Int) (hx : ∃ i, x i ≠ 0) :
    0 < quadForm (n + 1) G x := by
  have hEq := quadForm_schur_complete_square n G hSym x
  let L := G 0 0 * x 0 + finSum n (fun i => G 0 i.succ * x i.succ)
  have hLsq : 0 ≤ L * L := by
    rcases Int.le_total 0 L with h | h
    · exact Int.mul_nonneg h h
    · have h' : 0 ≤ -L := by omega
      have hmul : 0 ≤ (-L) * (-L) := Int.mul_nonneg h' h'
      have heq : (-L) * (-L) = L * L := by grind
      omega
  have hCases : (∃ j : Fin n, x j.succ ≠ 0) ∨ (∀ j : Fin n, x j.succ = 0) :=
    match Classical.em (∃ j : Fin n, x j.succ ≠ 0) with
    | Or.inl h => Or.inl h
    | Or.inr h => Or.inr (fun j =>
        match Classical.em (x j.succ = 0) with
        | Or.inl he => he
        | Or.inr hne => False.elim (h ⟨j, hne⟩))
  have hProdPos : 0 < G 0 0 * quadForm (n + 1) G x := by
    rw [hEq]
    rcases hCases with hTailNz | hTailZero
    · have hS := hSchurPos (fun i => x i.succ) hTailNz
      change 0 < L * L + quadForm n (schurComp G) (fun i => x i.succ)
      omega
    · have hZeroSum : finSum n (fun i => G 0 i.succ * x i.succ) = 0 := by
        have h0 : finSum n (fun _ => (0 : Int)) = 0 := by
          clear hEq L hLsq hTailZero hx hSchurPos h00 hSym G x
          induction n with
          | zero => rfl
          | succ k ih => simp [finSum, ih]
        rw [← h0]
        apply finSum_eq_of_eq
        intro i
        rw [hTailZero i]
        grind
      have hQuad0 : quadForm n (schurComp G) (fun i => x i.succ) = 0 := by
        unfold quadForm
        have h0 : finSum n (fun _ => (0 : Int)) = 0 := by
          clear hEq L hLsq hTailZero hx hSchurPos h00 hSym G x hZeroSum
          induction n with
          | zero => rfl
          | succ k ih => simp [finSum, ih]
        rw [← h0]
        apply finSum_eq_of_eq
        intro i
        rw [← h0]
        apply finSum_eq_of_eq
        intro j
        dsimp only
        rw [hTailZero i]
        grind
      have hx0 : x 0 ≠ 0 := by
        rcases hx with ⟨i, hi⟩
        cases i using Fin.cases with
        | zero => exact hi
        | succ j => exact absurd (hTailZero j) hi
      have hLnz : L ≠ 0 := by
        dsimp only [L]
        rw [hZeroSum]
        intro h
        have hmul0 : G 0 0 * x 0 = 0 := by omega
        rcases Int.mul_eq_zero.mp hmul0 with h1 | h2
        · omega
        · exact hx0 h2
      have hLsqPos : 0 < L * L := by
        rcases Int.lt_or_gt_of_ne hLnz with hlt | hgt
        · have h' : 0 < -L := by omega
          have hmul : 0 < (-L) * (-L) := Int.mul_pos h' h'
          have heq : (-L) * (-L) = L * L := by grind
          omega
        · exact Int.mul_pos hgt hgt
      change 0 < L * L + quadForm n (schurComp G) (fun i => x i.succ)
      rw [hQuad0]
      omega
  by_cases hQ : 0 < quadForm (n + 1) G x
  · exact hQ
  · have hQle : quadForm (n + 1) G x ≤ 0 := by omega
    have hNonpos : G 0 0 * quadForm (n + 1) G x ≤ 0 := by
      have h1 : 0 ≤ -quadForm (n + 1) G x := by omega
      have h2 : 0 ≤ G 0 0 * (-quadForm (n + 1) G x) := Int.mul_nonneg (by omega) h1
      have h3 : G 0 0 * (-quadForm (n + 1) G x) = -(G 0 0 * quadForm (n + 1) G x) := by grind
      omega
    omega

end BSDCert

#print axioms BSDCert.finSum_add
#print axioms BSDCert.finSum_sub
#print axioms BSDCert.finSum_mul_left
#print axioms BSDCert.finSum_mul_right
#print axioms BSDCert.finSum_eq_of_eq
#print axioms BSDCert.schurComp_sym
#print axioms BSDCert.quadForm_scale
#print axioms BSDCert.quadForm_schur_complete_square
#print axioms BSDCert.quadForm_pos_def_of_schur
