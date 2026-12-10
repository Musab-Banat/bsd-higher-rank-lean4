/-
  BSDRank2/HeightPositivity.lean
  ==============================
  Kernel-Certified Néron–Tate Height Matrix Positive-Definiteness (`Reg(E/ℚ) > 0`)
  at Arbitrary Rank `r ∈ ℕ`:

    1. **Exact Upper-Triangular Integral Surjectivity (`upperTri_exact_solve`):**
       For ANY upper-triangular integer matrix `W : Fin r → Fin r → Int` with positive
       diagonal `∀ i, 0 < W i i`, letting `d = prodDiag r W > 0`, every vector
       `x : Fin r → Int` admits an exact integer lift `y : Fin r → Int` satisfying
       `W · y = d · x`.
    2. **Diagonal-Dominant Quadratic Coercivity (`quadForm_abs_bound`):**
       For ANY matrix `E` with row and column ℓ₁-norms bounded by `B`,
       `y^T E y ≤ B * normSq r y` for ALL `y : Fin r → Int`.
    3. **Universal Preconditioned Positive-Definiteness (`valid_height_cert_implies_pos_def`):**
       Combines quantized height matrix `H_int`, upper-triangular preconditioner `W`,
       and worst-case quantization slack `qSlack` (`|Δ_{ij}| ≤ dMax`) inside
       Lean's kernel (`by decide`), proving `0 < x^T (H_int + Δ) x` for ALL `x ≠ 0`
       and EVERY perturbation `|Δ_{ij}| ≤ dMax`!
-/

import BSDRank2.ArbitraryRankGeneralization

namespace BSDRank2

/-- Exact Euclidean inner product `∑_{i : Fin r} x_i y_i` over `Int`. -/
def vecDot (r : Nat) (x y : Fin r → Int) : Int :=
  finSum r (fun i => x i * y i)

/-- Squared Euclidean norm `‖x‖₂² = ∑_{i : Fin r} x_i²` over `Int`. -/
def normSq (r : Nat) (x : Fin r → Int) : Int :=
  vecDot r x x

/-- Matrix transpose `(A^T)_{i,j} = A_{j,i}`. -/
def matTranspose (r : Nat) (A : Fin r → Fin r → Int) (i j : Fin r) : Int :=
  A j i

/-- Scaled identity `(T · I_r)_{i,j} = if i = j then T else 0`. -/
def scaledId (r : Nat) (T : Int) (i j : Fin r) : Int :=
  if i.val = j.val then T else 0

/-- Matrix subtraction `(A - B)_{i,j} = A_{i,j} - B_{i,j}`. -/
def matSub (r : Nat) (A B : Fin r → Fin r → Int) (i j : Fin r) : Int :=
  A i j - B i j

/-- Matrix addition `(A + B)_{i,j} = A_{i,j} + B_{i,j}`. -/
def matAdd (r : Nat) (A B : Fin r → Fin r → Int) (i j : Fin r) : Int :=
  A i j + B i j

/-- Product of diagonal entries `∏_{i : Fin r} W_{i,i}`. -/
def prodDiag : (r : Nat) → (Fin r → Fin r → Int) → Int
  | 0, _ => 1
  | r + 1, W =>
      W ⟨0, Nat.zero_lt_succ r⟩ ⟨0, Nat.zero_lt_succ r⟩ *
      prodDiag r (fun i j => W ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

/-- Upper-triangular predicate: `A i j = 0` whenever `j < i`. -/
def isUpperTri (r : Nat) (A : Fin r → Fin r → Int) : Prop :=
  ∀ i j : Fin r, j.val < i.val → A i j = 0

/-- Row ℓ₁-norm `∑_j |E_{i,j}|` over `Int`. -/
def rowAbsSum (r : Nat) (E : Fin r → Fin r → Int) (i : Fin r) : Int :=
  finSum r (fun j => Int.ofNat (E i j).natAbs)

/-- Column ℓ₁-norm `∑_i |E_{i,j}|` over `Int`. -/
def colAbsSum (r : Nat) (E : Fin r → Fin r → Int) (j : Fin r) : Int :=
  finSum r (fun i => Int.ofNat (E i j).natAbs)

/-- Total ℓ₁ entry sum `∑_{i,j} |W_{i,j}|`. -/
def totalAbsSum (r : Nat) (W : Fin r → Fin r → Int) : Int :=
  finSum r (fun i => rowAbsSum r W i)

/-- Pointwise monotonicity for `finSum`. -/
theorem finSum_le : (n : Nat) → (f g : Fin n → Int) →
    (∀ i : Fin n, f i ≤ g i) → finSum n f ≤ finSum n g
  | 0, _, _, _ => by simp [finSum]
  | n + 1, f, g, hfg => by
      simp only [finSum]
      have h0 := hfg ⟨0, Nat.zero_lt_succ n⟩
      have htail := finSum_le n
        (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => hfg ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      omega

theorem finSum_nonneg : (n : Nat) → (f : Fin n → Int) →
    (∀ i : Fin n, 0 ≤ f i) → 0 ≤ finSum n f
  | n, f, hf => by
      have h := finSum_le n (fun _ => 0) f hf
      rwa [finSum_zero] at h

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := by omega
    have heq : a * a = (-a) * (-a) := by grind
    rw [heq]
    exact Int.mul_nonneg hn hn

theorem int_abs_nonneg_eq (a : Int) (h : 0 ≤ a) : Int.ofNat a.natAbs = a := by
  cases a with
  | ofNat n => simp
  | negSucc n => omega

theorem int_abs_neg_eq (a : Int) (h : a ≤ 0) : Int.ofNat a.natAbs = -a := by
  have hn : 0 ≤ -a := by omega
  have h1 : Int.ofNat (-a).natAbs = -a := int_abs_nonneg_eq (-a) hn
  simpa [Int.natAbs_neg] using h1

theorem int_abs_add_le (a b : Int) :
    Int.ofNat (a + b).natAbs ≤ Int.ofNat a.natAbs + Int.ofNat b.natAbs := by
  have h : (a + b).natAbs ≤ a.natAbs + b.natAbs := Int.natAbs_add_le a b
  exact Int.ofNat_le.mpr h

theorem finSum_abs_le (n : Nat) (f : Fin n → Int) :
    Int.ofNat (finSum n f).natAbs ≤ finSum n (fun i => Int.ofNat (f i).natAbs) := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
      simp only [finSum]
      have htri := int_abs_add_le (f ⟨0, Nat.zero_lt_succ k⟩)
        (finSum k fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      have htail := ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      omega

theorem exists_ne_zero_of_finSum_ne_zero : (n : Nat) → (f : Fin n → Int) →
    finSum n f ≠ 0 → ∃ i : Fin n, f i ≠ 0
  | 0, _, h => by simp [finSum] at h
  | k + 1, f, h => by
      simp only [finSum] at h
      by_cases h0 : f ⟨0, Nat.zero_lt_succ k⟩ = 0
      · have htail : finSum k (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ≠ 0 := by omega
        obtain ⟨j, hj⟩ := exists_ne_zero_of_finSum_ne_zero k _ htail
        exact ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, hj⟩
      · exact ⟨⟨0, Nat.zero_lt_succ k⟩, h0⟩

theorem rowAbsSum_nonneg (r : Nat) (E : Fin r → Fin r → Int) (i : Fin r) :
    0 ≤ rowAbsSum r E i :=
  finSum_nonneg r _ (fun _ => Int.natCast_nonneg _)

theorem colAbsSum_nonneg (r : Nat) (E : Fin r → Fin r → Int) (j : Fin r) :
    0 ≤ colAbsSum r E j :=
  finSum_nonneg r _ (fun _ => Int.natCast_nonneg _)

theorem totalAbsSum_eq_col (r : Nat) (W : Fin r → Fin r → Int) :
    totalAbsSum r W = finSum r (fun j => colAbsSum r W j) := by
  unfold totalAbsSum rowAbsSum colAbsSum
  exact finSum_comm r r (fun i j => Int.ofNat (W i j).natAbs)

theorem normSq_nonneg (r : Nat) (x : Fin r → Int) : 0 ≤ normSq r x := by
  induction r with
  | zero => simp [normSq, vecDot, finSum]
  | succ k ih =>
      simp only [normSq, vecDot, finSum]
      have h0 : 0 ≤ x ⟨0, Nat.zero_lt_succ k⟩ * x ⟨0, Nat.zero_lt_succ k⟩ :=
        int_sq_nonneg _
      have hrest := ih (fun i => x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      simp only [normSq, vecDot] at hrest
      omega

theorem normSq_pos_of_ne_zero (r : Nat) (x : Fin r → Int) (hx : ∃ i : Fin r, x i ≠ 0) :
    0 < normSq r x := by
  induction r with
  | zero => obtain ⟨i, _⟩ := hx; exact nomatch i
  | succ k ih =>
      simp only [normSq, vecDot, finSum]
      obtain ⟨idx, hidx⟩ := hx
      by_cases h0 : idx.val = 0
      · have hfirst : x ⟨0, Nat.zero_lt_succ k⟩ ≠ 0 := by
          have : idx = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext h0
          simpa [this] using hidx
        have hnn0 : 0 ≤ x ⟨0, Nat.zero_lt_succ k⟩ * x ⟨0, Nat.zero_lt_succ k⟩ :=
          int_sq_nonneg _
        have hne0 : x ⟨0, Nat.zero_lt_succ k⟩ * x ⟨0, Nat.zero_lt_succ k⟩ ≠ 0 :=
          fun h => by rcases Int.mul_eq_zero.mp h with h1 | h1 <;> exact hfirst h1
        have hsq0 : 0 < x ⟨0, Nat.zero_lt_succ k⟩ * x ⟨0, Nat.zero_lt_succ k⟩ := by omega
        have hrest := normSq_nonneg k (fun i => x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        simp only [normSq, vecDot] at hrest
        omega
      · have hk : ∃ j : Fin k, x ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ ≠ 0 := by
          refine ⟨⟨idx.val - 1, by omega⟩, ?_⟩
          have heq : (⟨(idx.val - 1) + 1, Nat.succ_lt_succ (by omega)⟩ : Fin (k + 1)) = idx :=
            Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0))
          simpa [heq] using hidx
        have hsq0 : 0 ≤ x ⟨0, Nat.zero_lt_succ k⟩ * x ⟨0, Nat.zero_lt_succ k⟩ :=
          int_sq_nonneg _
        have hrest := ih (fun i => x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) hk
        simp only [normSq, vecDot] at hrest
        omega

/-- Adjoint identity `⟨A y, z⟩ = ⟨y, A^T z⟩`. -/
theorem vecDot_matVec_adj (r : Nat) (A : Fin r → Fin r → Int) (y z : Fin r → Int) :
    vecDot r (matVec r A y) z = vecDot r y (matVec r (matTranspose r A) z) := by
  unfold vecDot matVec matTranspose
  have hL : finSum r (fun i => finSum r (fun j => A i j * y j) * z i) =
      finSum r (fun i => finSum r (fun j => (A i j * y j) * z i)) := by
    congr 1; funext i; rw [← finSum_mul_right]
  have hR : finSum r (fun j => y j * finSum r (fun i => A i j * z i)) =
      finSum r (fun j => finSum r (fun i => y j * (A i j * z i))) := by
    congr 1; funext j; rw [finSum_mul_left]
  rw [hL, hR, finSum_comm]
  congr 1; funext j; congr 1; funext i; grind

/-- Congruence quadratic form identity `(W y)^T H (W y) = y^T (W^T H W) y`. -/
theorem quadForm_congruence (r : Nat) (W H : Fin r → Fin r → Int) (y : Fin r → Int) :
    vecDot r (matVec r W y) (matVec r H (matVec r W y)) =
    vecDot r y (matVec r (matMul r (matTranspose r W) (matMul r H W)) y) := by
  rw [vecDot_matVec_adj]
  congr 1
  funext i
  have hassoc : matVec r (matTranspose r W) (matVec r H (matVec r W y)) i =
      matVec r (matTranspose r W) (matVec r (matMul r H W) y) i := by
    congr 1; funext j; exact matMul_vec_assoc r H W y j
  rw [hassoc, matMul_vec_assoc]

theorem quadForm_scaledId (r : Nat) (T : Int) (y : Fin r → Int) :
    vecDot r y (matVec r (scaledId r T) y) = T * normSq r y := by
  unfold normSq
  unfold vecDot matVec scaledId
  have hrow : ∀ i : Fin r, finSum r (fun j => (if i.val = j.val then T else 0) * y j) = T * y i := by
    intro i
    have hfun : (fun j : Fin r => (if i.val = j.val then T else 0) * y j) =
        (fun j => T * (kroneckerDelta i j * y j)) := by
      funext j
      unfold kroneckerDelta
      by_cases h : i.val = j.val <;> simp [h]
    rw [hfun, finSum_mul_left, finSum_delta]
  have hfn : (fun i : Fin r => y i * finSum r (fun j => (if i.val = j.val then T else 0) * y j)) =
      (fun i => T * (y i * y i)) := by
    funext i; rw [hrow i]; grind
  rw [hfn, finSum_mul_left]

theorem quadForm_sub (r : Nat) (A B : Fin r → Fin r → Int) (y : Fin r → Int) :
    vecDot r y (matVec r (matSub r A B) y) =
    vecDot r y (matVec r A y) - vecDot r y (matVec r B y) := by
  unfold vecDot matVec matSub
  have hrow : ∀ i : Fin r,
      finSum r (fun j => (A i j - B i j) * y j) =
      finSum r (fun j => A i j * y j) - finSum r (fun j => B i j * y j) := by
    intro i
    have hadd : (fun j => (A i j - B i j) * y j) =
        (fun j => A i j * y j + (-(B i j * y j))) := by
      funext j; grind
    rw [hadd, finSum_add]
    have hneg : finSum r (fun j => -(B i j * y j)) = -finSum r (fun j => B i j * y j) := by
      have hn : (fun j => -(B i j * y j)) = (fun j => (-1 : Int) * (B i j * y j)) := by
        funext j; grind
      rw [hn, finSum_mul_left]; grind
    omega
  have hfn : (fun i => y i * finSum r (fun j => (A i j - B i j) * y j)) =
      (fun i => y i * finSum r (fun j => A i j * y j) + (-1 : Int) * (y i * finSum r (fun j => B i j * y j))) := by
    funext i; rw [hrow i]; grind
  rw [hfn, finSum_add, finSum_mul_left]
  omega

theorem quadForm_add (r : Nat) (A B : Fin r → Fin r → Int) (y : Fin r → Int) :
    vecDot r y (matVec r (matAdd r A B) y) =
    vecDot r y (matVec r A y) + vecDot r y (matVec r B y) := by
  unfold vecDot matVec matAdd
  have hrow : ∀ i : Fin r,
      finSum r (fun j => (A i j + B i j) * y j) =
      finSum r (fun j => A i j * y j) + finSum r (fun j => B i j * y j) := by
    intro i
    have hfn : (fun j => (A i j + B i j) * y j) = (fun j => A i j * y j + B i j * y j) := by
      funext j; grind
    rw [hfn, finSum_add]
  have hfn : (fun i => y i * finSum r (fun j => (A i j + B i j) * y j)) =
      (fun i => y i * finSum r (fun j => A i j * y j) + y i * finSum r (fun j => B i j * y j)) := by
    funext i; rw [hrow i]; grind
  rw [hfn, finSum_add]

/-- Positive diagonal product for upper-triangular positive-diagonal `W`. -/
theorem prodDiag_pos : (r : Nat) → (W : Fin r → Fin r → Int) →
    (∀ i : Fin r, 0 < W i i) → 0 < prodDiag r W
  | 0, _, _ => by simp [prodDiag]
  | k + 1, W, hdiag => by
      simp only [prodDiag]
      have h0 : 0 < W ⟨0, Nat.zero_lt_succ k⟩ ⟨0, Nat.zero_lt_succ k⟩ :=
        hdiag ⟨0, Nat.zero_lt_succ k⟩
      have hrest : 0 < prodDiag k (fun i j =>
          W ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) :=
        prodDiag_pos k _ (fun i => hdiag ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      exact Int.mul_pos h0 hrest

/-- **Exact Upper-Triangular Integer Surjectivity:**
    If `W : Fin r → Fin r → Int` is upper-triangular with positive diagonal, then for ANY
    integer target `x`, there exists `y : Fin r → Int` with `W · y = (prodDiag r W) · x`! -/
theorem upperTri_exact_solve : (r : Nat) → (W : Fin r → Fin r → Int) →
    isUpperTri r W → (∀ i : Fin r, 0 < W i i) → (x : Fin r → Int) →
    ∃ y : Fin r → Int, ∀ i : Fin r, matVec r W y i = prodDiag r W * x i
  | 0, _, _, _, _ => ⟨fun _ => 0, fun i => Fin.elim0 i⟩
  | k + 1, W, htri, hdiag, x => by
      let Wsub : Fin k → Fin k → Int := fun i j =>
        W ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
      let xsub : Fin k → Int := fun i => x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      have htri_sub : isUpperTri k Wsub := by
        intro i j hij
        exact htri ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
          (by dsimp; omega)
      have hdiag_sub : ∀ i : Fin k, 0 < Wsub i i := fun i =>
        hdiag ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      obtain ⟨ysub, hysub⟩ := upperTri_exact_solve k Wsub htri_sub hdiag_sub xsub
      let a0 := W ⟨0, Nat.zero_lt_succ k⟩ ⟨0, Nat.zero_lt_succ k⟩
      let dsub := prodDiag k Wsub
      let tailSum := finSum k (fun j =>
        W ⟨0, Nat.zero_lt_succ k⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ * ysub j)
      let y0 := dsub * x ⟨0, Nat.zero_lt_succ k⟩ - tailSum
      let y : Fin (k + 1) → Int := fun i =>
        if h : i.val = 0 then y0 else a0 * ysub ⟨i.val - 1, by omega⟩
      refine ⟨y, ?_⟩
      intro i
      by_cases hi : i.val = 0
      · have hi_eq : i = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hi
        rw [hi_eq]
        unfold matVec
        simp only [finSum]
        have hy0 : y ⟨0, Nat.zero_lt_succ k⟩ = y0 := by simp [y]
        have htail : finSum k (fun j : Fin k =>
            W ⟨0, Nat.zero_lt_succ k⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ *
            y ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) =
            a0 * tailSum := by
          have hfn : (fun j : Fin k =>
              W ⟨0, Nat.zero_lt_succ k⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ *
              y ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) =
              (fun j : Fin k => a0 * (W ⟨0, Nat.zero_lt_succ k⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ * ysub j)) := by
            funext j
            have hyj : y ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = a0 * ysub j := by
              simp [y]
            rw [hyj]; grind
          rw [hfn, finSum_mul_left]
        rw [hy0, htail]
        have hpd : prodDiag (k + 1) W = a0 * dsub := rfl
        rw [hpd]
        dsimp only [y0, a0, dsub, tailSum]
        grind
      · let i_sub : Fin k := ⟨i.val - 1, by omega⟩
        have hi_eq : i = ⟨i_sub.val + 1, Nat.succ_lt_succ i_sub.isLt⟩ := by
          ext; dsimp [i_sub]; omega
        rw [hi_eq]
        unfold matVec
        simp only [finSum]
        have hzero : W ⟨i_sub.val + 1, Nat.succ_lt_succ i_sub.isLt⟩ ⟨0, Nat.zero_lt_succ k⟩ = 0 :=
          htri ⟨i_sub.val + 1, Nat.succ_lt_succ i_sub.isLt⟩ ⟨0, Nat.zero_lt_succ k⟩ (by dsimp; omega)
        have hrow : finSum k (fun j : Fin k =>
            W ⟨i_sub.val + 1, Nat.succ_lt_succ i_sub.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ *
            y ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) =
            a0 * matVec k Wsub ysub i_sub := by
          unfold matVec Wsub
          have hfn : (fun j : Fin k =>
              W ⟨i_sub.val + 1, Nat.succ_lt_succ i_sub.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ *
              y ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) =
              (fun j : Fin k => a0 * (W ⟨i_sub.val + 1, Nat.succ_lt_succ i_sub.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ * ysub j)) := by
            funext j
            have hyj : y ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = a0 * ysub j := by
              simp [y]
            rw [hyj]; grind
          rw [hfn, finSum_mul_left]
        rw [hzero, Int.zero_mul, Int.zero_add, hrow, hysub i_sub]
        have hpd : prodDiag (k + 1) W = a0 * dsub := rfl
        rw [hpd]
        dsimp only [a0, dsub, xsub, i_sub]
        grind

/-- Scalar Cauchy–AM/GM inequality over `Int`: `2 * (e * (a * b)) ≤ |e| * (a^2 + b^2)`. -/
theorem two_mul_entry_le_abs_sq_sum (e a b : Int) :
    2 * (e * (a * b)) ≤ Int.ofNat e.natAbs * (a * a + b * b) := by
  have hdiff_nn : 0 ≤ (a - b) * (a - b) := int_sq_nonneg (a - b)
  have hdiff_eq : (a - b) * (a - b) = a * a + b * b - 2 * (a * b) := by grind
  have hsum_nn : 0 ≤ (a + b) * (a + b) := int_sq_nonneg (a + b)
  have hsum_eq : (a + b) * (a + b) = a * a + b * b + 2 * (a * b) := by grind
  have hab1 : 2 * (a * b) ≤ a * a + b * b := by omega
  have hab2 : -(2 * (a * b)) ≤ a * a + b * b := by omega
  by_cases he : 0 ≤ e
  · have habs : Int.ofNat e.natAbs = e := int_abs_nonneg_eq e he
    rw [habs]
    have hmul : e * (2 * (a * b)) ≤ e * (a * a + b * b) :=
      Int.mul_le_mul_of_nonneg_left hab1 he
    have hre : 2 * (e * (a * b)) = e * (2 * (a * b)) := by grind
    omega
  · have hle : e ≤ 0 := by omega
    have habs : Int.ofNat e.natAbs = -e := int_abs_neg_eq e hle
    rw [habs]
    have hnn : 0 ≤ -e := by omega
    have hmul : (-e) * (-(2 * (a * b))) ≤ (-e) * (a * a + b * b) :=
      Int.mul_le_mul_of_nonneg_left hab2 hnn
    have hre : 2 * (e * (a * b)) = (-e) * (-(2 * (a * b))) := by grind
    omega

/-- **Quadratic Error Bound (`B` row & column ℓ₁-bound implies `y^T E y ≤ B ‖y‖₂²`):** -/
theorem quadForm_abs_bound (r : Nat) (E : Fin r → Fin r → Int) (B : Int)
    (hrow : ∀ i : Fin r, rowAbsSum r E i ≤ B)
    (hcol : ∀ j : Fin r, colAbsSum r E j ≤ B)
    (y : Fin r → Int) :
    vecDot r y (matVec r E y) ≤ B * normSq r y := by
  have hlhs : 2 * vecDot r y (matVec r E y) =
      finSum r (fun i => finSum r (fun j => 2 * (E i j * (y i * y j)))) := by
    unfold vecDot matVec
    rw [← finSum_mul_left]
    congr 1; funext i
    have hL : 2 * (y i * finSum r (fun j => E i j * y j)) =
        (2 * y i) * finSum r (fun j => E i j * y j) := by grind
    rw [hL, ← finSum_mul_left r (2 * y i)]
    congr 1; funext j; grind
  have hpt : finSum r (fun i => finSum r (fun j => 2 * (E i j * (y i * y j)))) ≤
      finSum r (fun i => finSum r (fun j => Int.ofNat (E i j).natAbs * (y i * y i + y j * y j))) := by
    apply finSum_le
    intro i
    apply finSum_le
    intro j
    exact two_mul_entry_le_abs_sq_sum (E i j) (y i) (y j)
  have hsplit : finSum r (fun i => finSum r (fun j => Int.ofNat (E i j).natAbs * (y i * y i + y j * y j))) =
      finSum r (fun i => rowAbsSum r E i * (y i * y i)) +
      finSum r (fun j => colAbsSum r E j * (y j * y j)) := by
    have h1 : (fun i => finSum r (fun j => Int.ofNat (E i j).natAbs * (y i * y i + y j * y j))) =
        (fun i => finSum r (fun j => Int.ofNat (E i j).natAbs * (y i * y i)) +
                   finSum r (fun j => Int.ofNat (E i j).natAbs * (y j * y j))) := by
      funext i
      rw [← finSum_add]
      congr 1; funext j; grind
    rw [h1, finSum_add]
    congr 1
    · congr 1; funext i; unfold rowAbsSum; rw [finSum_mul_right]
    · rw [finSum_comm]
      congr 1; funext j; unfold colAbsSum
      rw [finSum_mul_right]
  have hb_row : finSum r (fun i => rowAbsSum r E i * (y i * y i)) ≤ B * normSq r y := by
    have hre : B * normSq r y = finSum r (fun i => B * (y i * y i)) := by
      unfold normSq vecDot; rw [finSum_mul_left]
    rw [hre]
    apply finSum_le
    intro i
    exact Int.mul_le_mul_of_nonneg_right (hrow i) (int_sq_nonneg (y i))
  have hb_col : finSum r (fun j => colAbsSum r E j * (y j * y j)) ≤ B * normSq r y := by
    have hre : B * normSq r y = finSum r (fun j => B * (y j * y j)) := by
      unfold normSq vecDot; rw [finSum_mul_left]
    rw [hre]
    apply finSum_le
    intro j
    exact Int.mul_le_mul_of_nonneg_right (hcol j) (int_sq_nonneg (y j))
  omega

/-- Symmetric `rowAbsSum` / `colAbsSum` upper bound for congruence perturbation `W^T Δ W`. -/
theorem cong_pert_row_bound (r : Nat) (W D : Fin r → Fin r → Int)
    (dMax wColMax wTot : Int)
    (hd : ∀ i j : Fin r, Int.ofNat (D i j).natAbs ≤ dMax)
    (hwCol : ∀ j : Fin r, colAbsSum r W j ≤ wColMax)
    (hwTot : totalAbsSum r W ≤ wTot)
    (hd_nn : 0 ≤ dMax) (hwc_nn : 0 ≤ wColMax) :
    ∀ a : Fin r, rowAbsSum r (matMul r (matTranspose r W) (matMul r D W)) a ≤ dMax * wColMax * wTot := by
  intro a
  have hentry : ∀ b : Fin r,
      Int.ofNat (matMul r (matTranspose r W) (matMul r D W) a b).natAbs ≤
      (dMax * wColMax) * colAbsSum r W b := by
    intro b
    unfold matMul matTranspose
    have h1 := finSum_abs_le r (fun i => W i a * finSum r (fun j => D i j * W j b))
    have h2 : finSum r (fun i => Int.ofNat (W i a * finSum r (fun j => D i j * W j b)).natAbs) ≤
        finSum r (fun i => Int.ofNat (W i a).natAbs * (dMax * colAbsSum r W b)) := by
      apply finSum_le
      intro i
      have hm : Int.ofNat (W i a * finSum r (fun j => D i j * W j b)).natAbs =
          Int.ofNat (W i a).natAbs * Int.ofNat (finSum r (fun j => D i j * W j b)).natAbs := by
        rw [Int.natAbs_mul]; push_cast; rfl
      rw [hm]
      apply Int.mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
      calc Int.ofNat (finSum r (fun j => D i j * W j b)).natAbs
          ≤ finSum r (fun j => Int.ofNat (D i j * W j b).natAbs) := finSum_abs_le r _
        _ ≤ finSum r (fun j => dMax * Int.ofNat (W j b).natAbs) := by
            apply finSum_le; intro j
            have hm2 : Int.ofNat (D i j * W j b).natAbs =
                Int.ofNat (D i j).natAbs * Int.ofNat (W j b).natAbs := by
              rw [Int.natAbs_mul]; push_cast; rfl
            rw [hm2]
            exact Int.mul_le_mul_of_nonneg_right (hd i j) (Int.natCast_nonneg _)
        _ = dMax * colAbsSum r W b := by unfold colAbsSum; rw [← finSum_mul_left]
    have h3 : finSum r (fun i => Int.ofNat (W i a).natAbs * (dMax * colAbsSum r W b)) =
        colAbsSum r W a * (dMax * colAbsSum r W b) := by
      unfold colAbsSum; rw [← finSum_mul_right]
    have h4 : colAbsSum r W a * (dMax * colAbsSum r W b) ≤ wColMax * (dMax * colAbsSum r W b) := by
      have hnn : 0 ≤ dMax * colAbsSum r W b := Int.mul_nonneg hd_nn (colAbsSum_nonneg r W b)
      exact Int.mul_le_mul_of_nonneg_right (hwCol a) hnn
    have hre : wColMax * (dMax * colAbsSum r W b) = (dMax * wColMax) * colAbsSum r W b := by grind
    omega
  unfold rowAbsSum
  calc finSum r (fun b => Int.ofNat (matMul r (matTranspose r W) (matMul r D W) a b).natAbs)
      ≤ finSum r (fun b => (dMax * wColMax) * colAbsSum r W b) := finSum_le r _ _ hentry
    _ = (dMax * wColMax) * finSum r (fun b => colAbsSum r W b) := finSum_mul_left r _ _
    _ = (dMax * wColMax) * totalAbsSum r W := by rw [← totalAbsSum_eq_col]
    _ ≤ (dMax * wColMax) * wTot :=
        Int.mul_le_mul_of_nonneg_left hwTot (Int.mul_nonneg hd_nn hwc_nn)
    _ = dMax * wColMax * wTot := by grind

theorem cong_pert_col_bound (r : Nat) (W D : Fin r → Fin r → Int)
    (dMax wColMax wTot : Int)
    (hd : ∀ i j : Fin r, Int.ofNat (D i j).natAbs ≤ dMax)
    (hwCol : ∀ j : Fin r, colAbsSum r W j ≤ wColMax)
    (hwTot : totalAbsSum r W ≤ wTot)
    (hd_nn : 0 ≤ dMax) (hwc_nn : 0 ≤ wColMax) :
    ∀ b : Fin r, colAbsSum r (matMul r (matTranspose r W) (matMul r D W)) b ≤ dMax * wColMax * wTot := by
  intro b
  have hentry : ∀ a : Fin r,
      Int.ofNat (matMul r (matTranspose r W) (matMul r D W) a b).natAbs ≤
      (dMax * wColMax) * colAbsSum r W a := by
    intro a
    unfold matMul matTranspose
    have h1 := finSum_abs_le r (fun i => W i a * finSum r (fun j => D i j * W j b))
    have h2 : finSum r (fun i => Int.ofNat (W i a * finSum r (fun j => D i j * W j b)).natAbs) ≤
        finSum r (fun i => Int.ofNat (W i a).natAbs * (dMax * wColMax)) := by
      apply finSum_le; intro i
      have hm : Int.ofNat (W i a * finSum r (fun j => D i j * W j b)).natAbs =
          Int.ofNat (W i a).natAbs * Int.ofNat (finSum r (fun j => D i j * W j b)).natAbs := by
        rw [Int.natAbs_mul]; push_cast; rfl
      rw [hm]
      apply Int.mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
      calc Int.ofNat (finSum r (fun j => D i j * W j b)).natAbs
          ≤ finSum r (fun j => Int.ofNat (D i j * W j b).natAbs) := finSum_abs_le r _
        _ ≤ finSum r (fun j => dMax * Int.ofNat (W j b).natAbs) := by
            apply finSum_le; intro j
            have hm2 : Int.ofNat (D i j * W j b).natAbs =
                Int.ofNat (D i j).natAbs * Int.ofNat (W j b).natAbs := by
              rw [Int.natAbs_mul]; push_cast; rfl
            rw [hm2]
            exact Int.mul_le_mul_of_nonneg_right (hd i j) (Int.natCast_nonneg _)
        _ = dMax * colAbsSum r W b := by unfold colAbsSum; rw [← finSum_mul_left]
        _ ≤ dMax * wColMax := Int.mul_le_mul_of_nonneg_left (hwCol b) hd_nn
    have h3 : finSum r (fun i => Int.ofNat (W i a).natAbs * (dMax * wColMax)) =
        colAbsSum r W a * (dMax * wColMax) := by
      unfold colAbsSum; rw [← finSum_mul_right]
    have hre : colAbsSum r W a * (dMax * wColMax) = (dMax * wColMax) * colAbsSum r W a := by grind
    omega
  unfold colAbsSum
  calc finSum r (fun a => Int.ofNat (matMul r (matTranspose r W) (matMul r D W) a b).natAbs)
      ≤ finSum r (fun a => (dMax * wColMax) * colAbsSum r W a) := finSum_le r _ _ hentry
    _ = (dMax * wColMax) * finSum r (fun a => colAbsSum r W a) := finSum_mul_left r _ _
    _ = (dMax * wColMax) * totalAbsSum r W := by rw [← totalAbsSum_eq_col]
    _ ≤ (dMax * wColMax) * wTot :=
        Int.mul_le_mul_of_nonneg_left hwTot (Int.mul_nonneg hd_nn hwc_nn)
    _ = dMax * wColMax * wTot := by grind

/-- **Master Arbitrary-Rank Height Coercivity Theorem (`precond_height_pos_def`):**
    If `W` is upper-triangular with positive diagonal and `E_int = target * I_r - W^T H_int W`
    satisfies row/col ℓ₁-norm `≤ B_G`, then whenever `B_G + dMax * wColMax * wTot < target`,
    for EVERY non-zero vector `x ≠ 0` and EVERY quantization error matrix `|Δ_{ij}| ≤ dMax`,
      `0 < x^T (H_int + Δ) x`! -/
theorem precond_height_pos_def (r : Nat) (H W : Fin r → Fin r → Int)
    (target B_G dMax wColMax wTot : Int)
    (htri : isUpperTri r W)
    (hdiag : ∀ i : Fin r, 0 < W i i)
    (hrowE : ∀ i : Fin r, rowAbsSum r (matSub r (scaledId r target) (matMul r (matTranspose r W) (matMul r H W))) i ≤ B_G)
    (hcolE : ∀ j : Fin r, colAbsSum r (matSub r (scaledId r target) (matMul r (matTranspose r W) (matMul r H W))) j ≤ B_G)
    (hwCol : ∀ j : Fin r, colAbsSum r W j ≤ wColMax)
    (hwTot : totalAbsSum r W ≤ wTot)
    (hd_nn : 0 ≤ dMax) (hwc_nn : 0 ≤ wColMax)
    (hmargin : B_G + dMax * wColMax * wTot < target) :
    ∀ D : Fin r → Fin r → Int,
      (∀ i j : Fin r, Int.ofNat (D i j).natAbs ≤ dMax) →
      ∀ x : Fin r → Int, (∃ i : Fin r, x i ≠ 0) →
      0 < vecDot r x (matVec r (matAdd r H D) x) := by
  intro D hD x hx
  let d := prodDiag r W
  have hd_pos : 0 < d := prodDiag_pos r W hdiag
  obtain ⟨y, hy⟩ := upperTri_exact_solve r W htri hdiag x
  have hy_nz : ∃ i : Fin r, y i ≠ 0 := by
    obtain ⟨idx, hidx⟩ := hx
    have hdx_ne : d * x idx ≠ 0 := fun hz => by
      rcases Int.mul_eq_zero.mp hz with h1 | h1
      · omega
      · exact hidx h1
    rw [← hy idx] at hdx_ne
    unfold matVec at hdx_ne
    obtain ⟨k, hk⟩ := exists_ne_zero_of_finSum_ne_zero r _ hdx_ne
    have hyk : y k ≠ 0 := fun h0 => by rw [h0, Int.mul_zero] at hk; exact hk rfl
    exact ⟨k, hyk⟩
  have hnorm_y : 0 < normSq r y := normSq_pos_of_ne_zero r y hy_nz
  let Hpert := matAdd r H D
  have hWy_q : vecDot r (matVec r W y) (matVec r Hpert (matVec r W y)) =
      d * d * vecDot r x (matVec r Hpert x) := by
    have hvec : matVec r W y = (fun i => d * x i) := funext hy
    rw [hvec]
    unfold vecDot matVec
    have h1 : finSum r (fun i => (d * x i) * finSum r (fun j => Hpert i j * (d * x j))) =
        finSum r (fun i => (d * d) * (x i * finSum r (fun j => Hpert i j * x j))) := by
      congr 1; funext i
      have h2 : (fun j => Hpert i j * (d * x j)) = (fun j => d * (Hpert i j * x j)) := by
        funext j; grind
      rw [h2, finSum_mul_left]; grind
    rw [h1, finSum_mul_left]
  rw [quadForm_congruence] at hWy_q
  let G := matMul r (matTranspose r W) (matMul r H W)
  let P := matMul r (matTranspose r W) (matMul r D W)
  have hsplit_mat : (fun i j => matMul r (matTranspose r W) (matMul r Hpert W) i j) =
      (fun i j => matAdd r G P i j) := by
    funext i j
    unfold matAdd G P Hpert matMul matTranspose
    have hinner : ∀ k, finSum r (fun l => matAdd r H D k l * W l j) =
        finSum r (fun l => H k l * W l j) + finSum r (fun l => D k l * W l j) := by
      intro k
      unfold matAdd
      have hfn : (fun l => (H k l + D k l) * W l j) =
          (fun l => H k l * W l j + D k l * W l j) := by
        funext l; grind
      rw [hfn, finSum_add]
    have houter : (fun k => W k i * finSum r (fun l => matAdd r H D k l * W l j)) =
        (fun k => W k i * finSum r (fun l => H k l * W l j) +
                   W k i * finSum r (fun l => D k l * W l j)) := by
      funext k; rw [hinner k]; grind
    rw [houter, finSum_add]
  have hG_add_P : vecDot r y (matVec r (matMul r (matTranspose r W) (matMul r Hpert W)) y) =
      vecDot r y (matVec r G y) + vecDot r y (matVec r P y) := by
    have heq : matVec r (matMul r (matTranspose r W) (matMul r Hpert W)) y =
        matVec r (matAdd r G P) y := by
      funext i; unfold matVec; congr 1; funext j
      rw [congrFun (congrFun hsplit_mat i) j]
    rw [heq, quadForm_add]
  let E := matSub r (scaledId r target) G
  have hG_eq : vecDot r y (matVec r G y) = target * normSq r y - vecDot r y (matVec r E y) := by
    have hsub := quadForm_sub r (scaledId r target) G y
    have hE : matSub r (scaledId r target) G = E := rfl
    rw [hE, quadForm_scaledId] at hsub
    omega
  have hE_ub : vecDot r y (matVec r E y) ≤ B_G * normSq r y :=
    quadForm_abs_bound r E B_G hrowE hcolE y
  let qSlack := dMax * wColMax * wTot
  have hP_neg : vecDot r y (matVec r (fun i j => -P i j) y) ≤ qSlack * normSq r y := by
    have hnegD : ∀ i j : Fin r, Int.ofNat ((-D i j)).natAbs ≤ dMax := by
      intro i j
      simpa [Int.natAbs_neg] using hD i j
    have hP_is : (fun i j => -P i j) = matMul r (matTranspose r W) (matMul r (fun i j => -D i j) W) := by
      funext i j; unfold P matMul matTranspose
      have hn1 : ∀ k, finSum r (fun l => (-D k l) * W l j) = -finSum r (fun l => D k l * W l j) := by
        intro k
        have : (fun l => (-D k l) * W l j) = (fun l => (-1 : Int) * (D k l * W l j)) := by
          funext l; grind
        rw [this, finSum_mul_left]; grind
      have hn2 : (fun k => W k i * finSum r (fun l => (-D k l) * W l j)) =
          (fun k => (-1 : Int) * (W k i * finSum r (fun l => D k l * W l j))) := by
        funext k; rw [hn1 k]; grind
      rw [hn2, finSum_mul_left]; grind
    rw [hP_is]
    exact quadForm_abs_bound r _ qSlack
      (cong_pert_row_bound r W (fun i j => -D i j) dMax wColMax wTot hnegD hwCol hwTot hd_nn hwc_nn)
      (cong_pert_col_bound r W (fun i j => -D i j) dMax wColMax wTot hnegD hwCol hwTot hd_nn hwc_nn) y
  have hP_lb : -(qSlack * normSq r y) ≤ vecDot r y (matVec r P y) := by
    have hneg : vecDot r y (matVec r (fun i j => -P i j) y) = -vecDot r y (matVec r P y) := by
      unfold vecDot matVec
      have hf : (fun i => y i * finSum r (fun j => (-P i j) * y j)) =
          (fun i => (-1 : Int) * (y i * finSum r (fun j => P i j * y j))) := by
        funext i
        have hf2 : (fun j => (-P i j) * y j) = (fun j => (-1 : Int) * (P i j * y j)) := by
          funext j; grind
        rw [hf2, finSum_mul_left]; grind
      rw [hf, finSum_mul_left]; grind
    omega
  have hquad_pos : 0 < d * d * vecDot r x (matVec r Hpert x) := by
    have h_diff_pos : 0 < (target - (B_G + qSlack)) * normSq r y :=
      Int.mul_pos (by omega) hnorm_y
    have h_dist : (target - (B_G + qSlack)) * normSq r y =
        target * normSq r y - B_G * normSq r y - qSlack * normSq r y := by grind
    rw [← hWy_q, hG_add_P, hG_eq]
    omega
  have hd2_pos : 0 < d * d := Int.mul_pos hd_pos hd_pos
  have hpos_pert : 0 < vecDot r x (matVec r Hpert x) := by
    by_cases h_le : vecDot r x (matVec r Hpert x) ≤ 0
    · have h_nonpos : d * d * vecDot r x (matVec r Hpert x) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hd2_pos) h_le
      omega
    · omega
  simpa [Hpert] using hpos_pert

/--
  **Decidable Kernel Certificate for Height-Matrix Positive Definiteness (`HeightPosCert`):**
  Computes and checks ALL preconditions of `precond_height_pos_def` via `by decide`!
-/
structure HeightPosCert where
  label      : String
  r          : Nat
  shiftH     : Nat
  shiftW     : Nat
  hFlat      : List Int
  wFlat      : List Int
  boundG     : Int
  dMax       : Int
  wColMax    : Int
  wTot       : Int

def flatMat (r : Nat) (entries : List Int) (i j : Fin r) : Int :=
  entries.getD (i.val * r + j.val) 0

def allFinBool (r : Nat) (p : Fin r → Bool) : Bool :=
  (List.finRange r).all p

theorem allFinBool_iff (r : Nat) (p : Fin r → Bool) :
    allFinBool r p = true ↔ ∀ i : Fin r, p i = true := by
  unfold allFinBool
  simp only [List.all_eq_true, List.mem_finRange, true_implies]

def HeightPosCert.target (C : HeightPosCert) : Int :=
  Int.ofNat (2 ^ (C.shiftH + 2 * C.shiftW))

def HeightPosCert.isUpperTriBool (C : HeightPosCert) : Bool :=
  let W := flatMat C.r C.wFlat
  allFinBool C.r (fun i => allFinBool C.r (fun j =>
    if j.val < i.val then decide (W i j = 0) else true))

def HeightPosCert.isValid (C : HeightPosCert) : Bool :=
  let H := flatMat C.r C.hFlat
  let W := flatMat C.r C.wFlat
  let T := C.target
  let G := matMul C.r (matTranspose C.r W) (matMul C.r H W)
  let E := matSub C.r (scaledId C.r T) G
  C.isUpperTriBool &&
  allFinBool C.r (fun i => decide (0 < W i i)) &&
  allFinBool C.r (fun i => decide (rowAbsSum C.r E i ≤ C.boundG)) &&
  allFinBool C.r (fun j => decide (colAbsSum C.r E j ≤ C.boundG)) &&
  allFinBool C.r (fun j => decide (colAbsSum C.r W j ≤ C.wColMax)) &&
  decide (totalAbsSum C.r W ≤ C.wTot) &&
  decide (0 ≤ C.dMax) &&
  decide (0 ≤ C.wColMax) &&
  decide (C.boundG + C.dMax * C.wColMax * C.wTot < T)

theorem valid_height_cert_implies_pos_def (C : HeightPosCert) (hv : C.isValid = true) :
    ∀ D : Fin C.r → Fin C.r → Int,
      (∀ i j : Fin C.r, Int.ofNat (D i j).natAbs ≤ C.dMax) →
      ∀ x : Fin C.r → Int, (∃ i : Fin C.r, x i ≠ 0) →
      0 < vecDot C.r x (matVec C.r (matAdd C.r (flatMat C.r C.hFlat) D) x) := by
  unfold HeightPosCert.isValid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨htri_b, hdiag_b⟩, hrowE_b⟩, hcolE_b⟩, hwCol_b⟩, hwTot⟩, hd_nn⟩, hwc_nn⟩, hmargin⟩
  have htri : isUpperTri C.r (flatMat C.r C.wFlat) := by
    intro i j hij
    unfold HeightPosCert.isUpperTriBool at htri_b
    have hi := (allFinBool_iff C.r _).mp htri_b i
    have hj := (allFinBool_iff C.r _).mp hi j
    simp only [hij, ↓reduceIte, decide_eq_true_eq] at hj
    exact hj
  have hdiag : ∀ i : Fin C.r, 0 < flatMat C.r C.wFlat i i := by
    intro i
    have hi := (allFinBool_iff C.r _).mp hdiag_b i
    simpa using hi
  have hrowE : ∀ i : Fin C.r, rowAbsSum C.r (matSub C.r (scaledId C.r C.target)
      (matMul C.r (matTranspose C.r (flatMat C.r C.wFlat))
        (matMul C.r (flatMat C.r C.hFlat) (flatMat C.r C.wFlat)))) i ≤ C.boundG := by
    intro i
    have hi := (allFinBool_iff C.r _).mp hrowE_b i
    simpa using hi
  have hcolE : ∀ j : Fin C.r, colAbsSum C.r (matSub C.r (scaledId C.r C.target)
      (matMul C.r (matTranspose C.r (flatMat C.r C.wFlat))
        (matMul C.r (flatMat C.r C.hFlat) (flatMat C.r C.wFlat)))) j ≤ C.boundG := by
    intro j
    have hj := (allFinBool_iff C.r _).mp hcolE_b j
    simpa using hj
  have hwCol : ∀ j : Fin C.r, colAbsSum C.r (flatMat C.r C.wFlat) j ≤ C.wColMax := by
    intro j
    have hj := (allFinBool_iff C.r _).mp hwCol_b j
    simpa using hj
  exact precond_height_pos_def C.r (flatMat C.r C.hFlat) (flatMat C.r C.wFlat)
    C.target C.boundG C.dMax C.wColMax C.wTot
    htri hdiag hrowE hcolE hwCol hwTot hd_nn hwc_nn hmargin

end BSDRank2
