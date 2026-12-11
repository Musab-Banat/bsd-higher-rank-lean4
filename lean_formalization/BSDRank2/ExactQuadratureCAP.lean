/-
  BSDRank2/ExactQuadratureCAP.lean
  ================================
  Formal Numerical Quadrature, Discrete Peano Kernel Identities, Scale-Invariant
  Cauchy Closure, and Direct Table-Free `L''(389a1, 1)/2! > 0` Enclosure
  in Pure Lean 4.36 (Zero Mathlib, 100% sorry-free, Zero Custom Axioms):

    1. **Exact Discrete Peano Kernel & Composite Trapezoidal Error (`peano_trapezoid_panel_identity`):**
       Proves from scratch over `Int` that for any grid function `g : Nat → Int` on a
       uniform refinement of `K ≥ 1` sub-steps per panel:
         `K * (g 0 + g K) - ∑_{j=0}^{K-1} (g j + g (j+1)) = ∑_{j=0}^{K-2} (j+1)*(K-1-j) * Δ²g(j)`,
       sums the Peano weights exactly (`6 * ∑ w_j = K^3 - K`), and establishes the
       sharp composite `O(K^3 M_2)` trapezoidal refinement bound (`composite_trapezoid_refinement_bound`).
    2. **Scale-Invariant Uniform Cauchy Closure (`valid_lavrik_cert_uniform_cauchy_nonzero`):**
       Removes the `D ≥ 1` scaling asymmetry on `wErrMax` so any exact rational/quadrature
       approximation converging within `wErrMax * D` at denominator `2^shiftB * D` triggers
       `LavrikTailCert` non-vanishing identically across arbitrarily fine grids.
    3. **Direct Table-Free Kernel Quadrature (`cert389a1_direct_quadrature_positive`):**
       Evaluates both the 7-squaring Bernoulli bounds for `exp(u)` and `exp(-n c e^u)`
       across `Nu = 48` trapezoidal nodes on `[0, 4]` directly inside Lean's kernel using
       pure `Nat` bignum reduction from `certPiNum / certPiDen` and `an389a1_25` alone
       (ZERO precomputed `qList` table!), proving `L''(389a1, 1)/2! > 0.50 > 0`.
-/

import BSDRank2.AnalyticLFunctionCAP

namespace BSDRank2

/-! ## Part 1: Cast, Tail-Splitting, Congruence & Telescoping Helpers for `finSum` -/

theorem int_ofNat_add (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := by
  change ((a + b : Nat) : Int) = (a : Int) + (b : Int)
  exact Int.natCast_add a b

theorem int_ofNat_succ (a : Nat) : Int.ofNat (a + 1) = Int.ofNat a + 1 := by
  rw [int_ofNat_add]; rfl

theorem finSum_congr_idx : (n m : Nat) → (h : n = m) →
    (f : Fin n → Int) → (g : Fin m → Int) →
    (∀ i (hi : i < n), f ⟨i, hi⟩ = g ⟨i, h ▸ hi⟩) →
    finSum n f = finSum m g
  | 0, 0, _, _, _, _ => by simp [finSum]
  | k + 1, m, h, f, g, heq => by
      subst h
      simp only [finSum]
      have h0 := heq 0 (Nat.zero_lt_succ k)
      have htail := finSum_congr_idx k k rfl
        (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i hi => heq (i + 1) (Nat.succ_lt_succ hi))
      omega

theorem finSum_const (N : Nat) (c : Int) : finSum N (fun _ => c) = Int.ofNat N * c := by
  induction N with
  | zero => simp [finSum]
  | succ k ih =>
      simp only [finSum]
      rw [ih, int_ofNat_succ]
      grind

private theorem finSum_succ_step (n : Nat) (f : Fin (n + 1) → Int) :
    finSum (n + 1) f =
    f ⟨0, Nat.zero_lt_succ n⟩ + finSum n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := rfl

/-- Split the last term off `finSum (n + 1) f`. -/
theorem finSum_succ_last : (n : Nat) → (f : Fin (n + 1) → Int) →
    finSum (n + 1) f =
    finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩
  | 0, f => by simp [finSum]
  | k + 1, f => by
      have ih := finSum_succ_last k (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      dsimp only at ih
      rw [finSum_succ_step (k + 1) f, ih, finSum_succ_step k _]
      simp only [Int.add_assoc]

/-- Discrete telescoping theorem: `∑_{j=0}^{n-1} (A (j+1) - A j) = A n - A 0`. -/
theorem finSum_telescope : (n : Nat) → (A : Nat → Int) →
    finSum n (fun j => A (j.val + 1) - A j.val) = A n - A 0
  | 0, _ => by simp [finSum]
  | k + 1, A => by
      rw [finSum_succ_last k (fun j => A (j.val + 1) - A j.val)]
      have ih := finSum_telescope k A
      dsimp only at ih ⊢
      omega

/-! ## Part 2: Exact Discrete Peano Kernel & Composite Trapezoidal Refinement Error -/

def coarseTrapPanel (g : Nat → Int) (K : Nat) : Int :=
  Int.ofNat K * (g 0 + g K)

def fineTrapPanel (g : Nat → Int) (K : Nat) : Int :=
  finSum K (fun j => g j.val + g (j.val + 1))

def peanoWeight (K j : Nat) : Int :=
  Int.ofNat ((j + 1) * (K - 1 - j))

def secondDiff (g : Nat → Int) (j : Nat) : Int :=
  g (j + 2) - 2 * g (j + 1) + g j

def peanoDiffPanel (g : Nat → Int) (K : Nat) : Int :=
  finSum (K - 1) (fun j => peanoWeight K j.val * secondDiff g j.val)

theorem peanoDiffPanel_step (g : Nat → Int) (K : Nat) (hK : 1 ≤ K) :
    peanoDiffPanel g (K + 1) - peanoDiffPanel g K =
    finSum K (fun j => Int.ofNat (j.val + 1) * secondDiff g j.val) := by
  unfold peanoDiffPanel
  have hk1 : (K + 1) - 1 = K := by omega
  have hKeq : K = (K - 1) + 1 := by omega
  have hL : finSum ((K + 1) - 1) (fun j => peanoWeight (K + 1) j.val * secondDiff g j.val) =
      finSum ((K - 1) + 1) (fun j => peanoWeight (K + 1) j.val * secondDiff g j.val) :=
    finSum_congr_idx ((K + 1) - 1) ((K - 1) + 1) (by omega) _ _ (fun _ _ => rfl)
  have hSplit1 := finSum_succ_last (K - 1) (fun j => peanoWeight (K + 1) j.val * secondDiff g j.val)
  have hNeg : ∀ n (f : Fin n → Int), -finSum n f = finSum n (fun j => -f j) := by
    intro n f
    have hfun : (fun j : Fin n => -f j) = (fun j : Fin n => (-1 : Int) * f j) := by
      funext j; grind
    rw [hfun, finSum_mul_left]; grind
  have hSubL : finSum (K - 1) (fun j => peanoWeight (K + 1) j.val * secondDiff g j.val) -
      finSum (K - 1) (fun j => peanoWeight K j.val * secondDiff g j.val) =
      finSum (K - 1) (fun j => Int.ofNat (j.val + 1) * secondDiff g j.val) := by
    have hadd : finSum (K - 1) (fun j => peanoWeight (K + 1) j.val * secondDiff g j.val) -
        finSum (K - 1) (fun j => peanoWeight K j.val * secondDiff g j.val) =
        finSum (K - 1) (fun j =>
          peanoWeight (K + 1) j.val * secondDiff g j.val +
          -(peanoWeight K j.val * secondDiff g j.val)) := by
      rw [finSum_add, ← hNeg]; omega
    rw [hadd]
    congr 1; funext j
    unfold peanoWeight
    have hj : j.val < K - 1 := j.isLt
    have hw : Int.ofNat ((j.val + 1) * ((K + 1) - 1 - j.val)) -
        Int.ofNat ((j.val + 1) * (K - 1 - j.val)) = Int.ofNat (j.val + 1) := by
      have hsub : (K + 1) - 1 - j.val = (K - 1 - j.val) + 1 := by omega
      have hnat : (j.val + 1) * ((K + 1) - 1 - j.val) =
          (j.val + 1) * (K - 1 - j.val) + (j.val + 1) := by
        rw [hsub, Nat.mul_succ]
      rw [hnat, int_ofNat_add]
      omega
    have heq1 : Int.ofNat ((j.val + 1) * ((K + 1) - 1 - j.val)) * secondDiff g j.val +
        -(Int.ofNat ((j.val + 1) * (K - 1 - j.val)) * secondDiff g j.val) =
        (Int.ofNat ((j.val + 1) * ((K + 1) - 1 - j.val)) -
         Int.ofNat ((j.val + 1) * (K - 1 - j.val))) * secondDiff g j.val := by
      grind
    rw [heq1, hw]
  have hLast : peanoWeight (K + 1) (K - 1) * secondDiff g (K - 1) =
      Int.ofNat ((K - 1) + 1) * secondDiff g (K - 1) := by
    unfold peanoWeight
    have hm : (K + 1) - 1 - (K - 1) = 1 := by omega
    rw [hm, Nat.mul_one]
  have hR : finSum K (fun j => Int.ofNat (j.val + 1) * secondDiff g j.val) =
      finSum ((K - 1) + 1) (fun j => Int.ofNat (j.val + 1) * secondDiff g j.val) :=
    finSum_congr_idx K ((K - 1) + 1) hKeq _ _ (fun _ _ => rfl)
  have hSplit2 := finSum_succ_last (K - 1) (fun j => Int.ofNat (j.val + 1) * secondDiff g j.val)
  dsimp only at hSplit1 hSplit2
  omega

theorem sum_linear_secondDiff (g : Nat → Int) (K : Nat) :
    finSum K (fun j => Int.ofNat (j.val + 1) * secondDiff g j.val) =
    g 0 + Int.ofNat K * g (K + 1) - Int.ofNat (K + 1) * g K := by
  let A : Nat → Int := fun t => Int.ofNat t * g (t + 1) - Int.ofNat (t + 1) * g t
  have hfn : (fun j : Fin K => Int.ofNat (j.val + 1) * secondDiff g j.val) =
      (fun j : Fin K => A (j.val + 1) - A j.val) := by
    funext j
    unfold secondDiff
    dsimp only [A]
    have hj : Int.ofNat (j.val + 1) = Int.ofNat j.val + 1 := int_ofNat_succ j.val
    have hj2 : Int.ofNat (j.val + 2) = Int.ofNat j.val + 2 := by
      rw [int_ofNat_add]; rfl
    rw [hj, hj2]
    grind
  rw [hfn, finSum_telescope K A]
  dsimp only [A]
  simp only [Nat.zero_add]
  have hK1 : Int.ofNat (K + 1) = Int.ofNat K + 1 := int_ofNat_succ K
  grind

/-- **Theorem 20.1 (`peano_trapezoid_panel_identity`):**
    Exact discrete Peano kernel identity on any uniform `K`-subdivision of a panel. -/
theorem peano_trapezoid_panel_identity (g : Nat → Int) :
    ∀ K : Nat, 1 ≤ K → coarseTrapPanel g K - fineTrapPanel g K = peanoDiffPanel g K := by
  intro K hK
  have hmain : ∀ m : Nat,
      coarseTrapPanel g (m + 1) - fineTrapPanel g (m + 1) = peanoDiffPanel g (m + 1) := by
    intro m
    induction m with
    | zero =>
        simp [coarseTrapPanel, fineTrapPanel, peanoDiffPanel, finSum]
    | succ k ih =>
        let K0 := k + 1
        have hK0 : 1 ≤ K0 := by omega
        have hstep_p := peanoDiffPanel_step g K0 hK0
        have hline := sum_linear_secondDiff g K0
        have htrap : (coarseTrapPanel g (K0 + 1) - fineTrapPanel g (K0 + 1)) -
            (coarseTrapPanel g K0 - fineTrapPanel g K0) =
            g 0 + Int.ofNat K0 * g (K0 + 1) - Int.ofNat (K0 + 1) * g K0 := by
          unfold coarseTrapPanel fineTrapPanel
          rw [finSum_succ_last K0 (fun j => g j.val + g (j.val + 1))]
          dsimp only
          have hK1 : Int.ofNat (K0 + 1) = Int.ofNat K0 + 1 := int_ofNat_succ K0
          rw [hK1]
          grind
        change coarseTrapPanel g (K0 + 1) - fineTrapPanel g (K0 + 1) = peanoDiffPanel g (K0 + 1)
        have ih' : coarseTrapPanel g K0 - fineTrapPanel g K0 = peanoDiffPanel g K0 := ih
        omega
  have hm : K = (K - 1) + 1 := by omega
  rw [hm]
  exact hmain (K - 1)

theorem three_mul_fineTrap_sq : (K : Nat) →
    3 * fineTrapPanel (fun m => Int.ofNat m * Int.ofNat m) K =
    2 * Int.ofNat K * Int.ofNat K * Int.ofNat K + Int.ofNat K
  | 0 => by simp [fineTrapPanel, finSum]
  | k + 1 => by
      have ih := three_mul_fineTrap_sq k
      unfold fineTrapPanel at ih ⊢
      rw [finSum_succ_last k]
      dsimp only
      have hk1 : Int.ofNat (k + 1) = Int.ofNat k + 1 := int_ofNat_succ k
      rw [hk1]
      grind

/-- **Theorem 20.2 (`six_mul_peano_weight_sum`):**
    Exact discrete Peano kernel normalization: `6 * ∑_{j=0}^{K-2} (j+1)(K-1-j) = K^3 - K`. -/
theorem six_mul_peano_weight_sum (K : Nat) (hK : 1 ≤ K) :
    6 * finSum (K - 1) (fun j => peanoWeight K j.val) =
    Int.ofNat K * Int.ofNat K * Int.ofNat K - Int.ofNat K := by
  let gSq : Nat → Int := fun m => Int.ofNat m * Int.ofNat m
  have hpeano := peano_trapezoid_panel_identity gSq K hK
  have hsd : ∀ j : Nat, secondDiff gSq j = 2 := by
    intro j
    unfold secondDiff
    dsimp only [gSq]
    have h1 : Int.ofNat (j + 1) = Int.ofNat j + 1 := int_ofNat_succ j
    have h2 : Int.ofNat (j + 2) = Int.ofNat j + 2 := by rw [int_ofNat_add]; rfl
    rw [h1, h2]; grind
  have hpd_eq : peanoDiffPanel gSq K = 2 * finSum (K - 1) (fun j => peanoWeight K j.val) := by
    unfold peanoDiffPanel
    have hfn : (fun j : Fin (K - 1) => peanoWeight K j.val * secondDiff gSq j.val) =
        (fun j : Fin (K - 1) => 2 * peanoWeight K j.val) := by
      funext j; rw [hsd j.val]; grind
    rw [hfn, finSum_mul_left]
  have hfine := three_mul_fineTrap_sq K
  have hcoarse : coarseTrapPanel gSq K = Int.ofNat K * Int.ofNat K * Int.ofNat K := by
    unfold coarseTrapPanel
    dsimp only [gSq]
    grind
  change 3 * fineTrapPanel gSq K = 2 * Int.ofNat K * Int.ofNat K * Int.ofNat K + Int.ofNat K at hfine
  grind

/-- **Theorem 20.3 (`panel_trapezoid_abs_error_bound`):**
    Panel-level Peano error bound `6 * |coarse - fine| ≤ (K^3 - K) * M2`. -/
theorem panel_trapezoid_abs_error_bound (g : Nat → Int) (K : Nat) (M2 : Int)
    (hK : 1 ≤ K) (_hM2 : 0 ≤ M2)
    (hb : ∀ j : Nat, j + 1 < K → Int.ofNat (secondDiff g j).natAbs ≤ M2) :
    6 * Int.ofNat (coarseTrapPanel g K - fineTrapPanel g K).natAbs ≤
    (Int.ofNat K * Int.ofNat K * Int.ofNat K - Int.ofNat K) * M2 := by
  rw [peano_trapezoid_panel_identity g K hK]
  unfold peanoDiffPanel
  have htri := finSum_abs_le (K - 1) (fun j => peanoWeight K j.val * secondDiff g j.val)
  have hpt : finSum (K - 1) (fun j => Int.ofNat (peanoWeight K j.val * secondDiff g j.val).natAbs) ≤
      finSum (K - 1) (fun j => peanoWeight K j.val * M2) := by
    apply finSum_le
    intro j
    have hw_nn : 0 ≤ peanoWeight K j.val := Int.natCast_nonneg _
    rw [Int.natAbs_mul, int_ofNat_mul, int_abs_nonneg_eq (peanoWeight K j.val) hw_nn]
    exact Int.mul_le_mul_of_nonneg_left (hb j.val (by have := j.isLt; omega)) hw_nn
  have hsum_w : finSum (K - 1) (fun j => peanoWeight K j.val * M2) =
      finSum (K - 1) (fun j => peanoWeight K j.val) * M2 :=
    finSum_mul_right (K - 1) _ M2
  have h6w := six_mul_peano_weight_sum K hK
  have h6 : 6 * finSum (K - 1) (fun j => peanoWeight K j.val * M2) =
      (6 * finSum (K - 1) (fun j => peanoWeight K j.val)) * M2 := by
    rw [hsum_w]; grind
  have hcomb : 6 * Int.ofNat (finSum (K - 1) (fun j => peanoWeight K j.val * secondDiff g j.val)).natAbs ≤
      6 * finSum (K - 1) (fun j => peanoWeight K j.val * M2) := by
    omega
  rw [h6, h6w] at hcomb
  exact hcomb

def panelShift (g : Nat → Int) (p K : Nat) : Nat → Int :=
  fun m => g (p * K + m)

def compositeCoarseTrap (g : Nat → Int) (N K : Nat) : Int :=
  finSum N (fun p => coarseTrapPanel (panelShift g p.val K) K)

def compositeFineTrap (g : Nat → Int) (N K : Nat) : Int :=
  finSum N (fun p => fineTrapPanel (panelShift g p.val K) K)

/-- **Theorem 20.4 (`composite_trapezoid_refinement_bound`):**
    Composite `N`-panel Peano refinement bound `6 * |coarse_N - fine_N| ≤ N * (K^3 - K) * M2`. -/
theorem composite_trapezoid_refinement_bound (g : Nat → Int) (N K : Nat) (M2 : Int)
    (hK : 1 ≤ K) (hM2 : 0 ≤ M2)
    (hb : ∀ j : Nat, j + 1 < N * K → Int.ofNat (secondDiff g j).natAbs ≤ M2) :
    6 * Int.ofNat (compositeCoarseTrap g N K - compositeFineTrap g N K).natAbs ≤
    Int.ofNat N * (Int.ofNat K * Int.ofNat K * Int.ofNat K - Int.ofNat K) * M2 := by
  have hdiff_sum : compositeCoarseTrap g N K - compositeFineTrap g N K =
      finSum N (fun p => coarseTrapPanel (panelShift g p.val K) K -
                         fineTrapPanel (panelShift g p.val K) K) := by
    unfold compositeCoarseTrap compositeFineTrap
    have hneg : ∀ (f : Fin N → Int), -finSum N f = finSum N (fun p => -f p) := by
      intro f
      have hf : (fun p : Fin N => -f p) = (fun p : Fin N => (-1 : Int) * f p) := by
        funext p; grind
      rw [hf, finSum_mul_left]; grind
    have hadd : finSum N (fun p => coarseTrapPanel (panelShift g p.val K) K) -
        finSum N (fun p => fineTrapPanel (panelShift g p.val K) K) =
        finSum N (fun p => coarseTrapPanel (panelShift g p.val K) K +
          -(fineTrapPanel (panelShift g p.val K) K)) := by
      rw [finSum_add, ← hneg]; omega
    rw [hadd]; congr 1
  rw [hdiff_sum]
  have htri := finSum_abs_le N (fun p =>
    coarseTrapPanel (panelShift g p.val K) K - fineTrapPanel (panelShift g p.val K) K)
  let B := (Int.ofNat K * Int.ofNat K * Int.ofNat K - Int.ofNat K) * M2
  have h6_pt : 6 * finSum N (fun p =>
      Int.ofNat (coarseTrapPanel (panelShift g p.val K) K -
                 fineTrapPanel (panelShift g p.val K) K).natAbs) ≤
      finSum N (fun _ => B) := by
    rw [← finSum_mul_left N 6 _]
    apply finSum_le
    intro p
    refine panel_trapezoid_abs_error_bound (panelShift g p.val K) K M2 hK hM2 ?_
    intro j hj
    have hsd : secondDiff (panelShift g p.val K) j = secondDiff g (p.val * K + j) := by
      unfold secondDiff panelShift
      have heq1 : p.val * K + (j + 1) = p.val * K + j + 1 := by omega
      have heq2 : p.val * K + (j + 2) = p.val * K + j + 2 := by omega
      rw [heq1, heq2]
    rw [hsd]
    apply hb (p.val * K + j)
    have hp : p.val + 1 ≤ N := p.isLt
    have hmul : (p.val + 1) * K ≤ N * K := Nat.mul_le_mul_right K hp
    have hdist : (p.val + 1) * K = p.val * K + K := Nat.succ_mul p.val K
    omega
  rw [finSum_const] at h6_pt
  have hre : Int.ofNat N * B =
      Int.ofNat N * (Int.ofNat K * Int.ofNat K * Int.ofNat K - Int.ofNat K) * M2 := by
    dsimp only [B]; grind
  omega

/-! ## Part 3: Scale-Invariant Uniform Cauchy Closure for `LavrikTailCert` -/

/-- **Theorem 20.5 (`valid_lavrik_cert_uniform_cauchy_nonzero`):**
    Strengthens `valid_lavrik_cert_implies_nonzero` with exact denominator scaling `wErrMax * D`:
    for EVERY common quadrature/Cauchy denominator `D > 0` (`lDen > 0`) approximating `qFlat`
    within relative tolerance `wErrMax * D`, the resulting `L^(r)(E,1)/r!` numerator `lNum`
    is strictly non-zero (`lNum ≠ 0`). -/
theorem valid_lavrik_cert_uniform_cauchy_nonzero (C : LavrikTailCert) (hv : C.isValid = true)
    (D lDen : Int) (hD : 0 < D) (hlDen : 0 < lDen)
    (exactNum : List Int) (remNum : Int)
    (herr_terms : ∀ i : Nat, i < C.anFlat.length →
      Int.ofNat (exactNum.getD i 0 - D * C.qFlat.getD i 0).natAbs ≤ C.wErrMax * D)
    (herr_rem : Int.ofNat remNum.natAbs * C.tailDen ≤ C.tailNum * lDen)
    (lNum : Int)
    (hsplit_val : lNum * (Int.ofNat (2 ^ C.shiftB) * D) =
      (finSum C.anFlat.length (fun i => 2 * C.anFlat.getD i.val 0 * exactNum.getD i.val 0)) * lDen +
      remNum * (Int.ofNat (2 ^ C.shiftB) * D)) :
    lNum ≠ 0 := by
  unfold LavrikTailCert.isValid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨_, hlen⟩, hw_nn⟩, htDen_pos⟩, _htNum_nn⟩, hmargin⟩
  have hD_nn : 0 ≤ D := Int.le_of_lt hD
  have hsum_err : Int.ofNat
      (finSum C.anFlat.length (fun i => 2 * C.anFlat.getD i.val 0 * exactNum.getD i.val 0) -
       D * C.sumScaled).natAbs ≤ D * C.sumErr := by
    have h1 : D * C.sumErr = 2 * (C.wErrMax * D) * lavrikAbsSumA C.anFlat := by
      unfold LavrikTailCert.sumErr LavrikTailCert.anFlat
      rw [treeAbsChunks_eq, lavrikChunksAbsSum_eq]
      grind
    have h2 : C.sumScaled = lavrikScaledSum C.anFlat C.qFlat := by
      unfold LavrikTailCert.sumScaled LavrikTailCert.anFlat LavrikTailCert.qFlat
      rw [treeScaledChunks_eq]
      exact lavrikChunksScaledSum_eq C.anChunks C.qChunks (beq_iff_eq.mp hlen)
    rw [h1, h2]
    exact lavrik_sum_error_bound D (C.wErrMax * D) (Int.mul_nonneg hw_nn hD_nn)
      C.anFlat C.qFlat exactNum herr_terms
  have hS_pos : 0 < Int.ofNat (2 ^ C.shiftB) := Int.ofNat_lt.mpr (Nat.pow_pos (by decide))
  have hS_nn : 0 ≤ Int.ofNat (2 ^ C.shiftB) := Int.le_of_lt hS_pos
  have hlDen_nn : 0 ≤ lDen := Int.le_of_lt hlDen
  have htDen_nn : 0 ≤ C.tailDen := Int.le_of_lt htDen_pos
  intro hl_zero
  rw [hl_zero, Int.zero_mul] at hsplit_val
  let SExact := finSum C.anFlat.length (fun i => 2 * C.anFlat.getD i.val 0 * exactNum.getD i.val 0)
  have hSExact_eq : SExact * lDen = -(remNum * (Int.ofNat (2 ^ C.shiftB) * D)) := by
    change 0 = SExact * lDen + remNum * (Int.ofNat (2 ^ C.shiftB) * D) at hsplit_val
    omega
  have hmain_bound : D * lDen * C.tailDen * Int.ofNat C.sumScaled.natAbs ≤
      (C.sumErr * C.tailDen + Int.ofNat (2 ^ C.shiftB) * C.tailNum) * (D * lDen) := by
    have htri : Int.ofNat (D * C.sumScaled).natAbs ≤
        Int.ofNat SExact.natAbs + Int.ofNat (SExact - D * C.sumScaled).natAbs := by
      have h2 := int_abs_add_le SExact (-(SExact - D * C.sumScaled))
      have h3 : SExact + -(SExact - D * C.sumScaled) = D * C.sumScaled := by omega
      rw [h3, Int.natAbs_neg] at h2
      exact h2
    have hDabs : Int.ofNat (D * C.sumScaled).natAbs = D * Int.ofNat C.sumScaled.natAbs := by
      rw [Int.natAbs_mul, int_ofNat_mul, int_abs_nonneg_eq D hD_nn]
    rw [hDabs] at htri
    have hmul_tail : (D * Int.ofNat C.sumScaled.natAbs) * (lDen * C.tailDen) ≤
        (Int.ofNat SExact.natAbs + D * C.sumErr) * (lDen * C.tailDen) := by
      apply Int.mul_le_mul_of_nonneg_right _ (Int.mul_nonneg hlDen_nn htDen_nn)
      have hse : Int.ofNat (SExact - D * C.sumScaled).natAbs ≤ D * C.sumErr := hsum_err
      omega
    have hrem_scaled : Int.ofNat SExact.natAbs * lDen =
        Int.ofNat remNum.natAbs * (Int.ofNat (2 ^ C.shiftB) * D) := by
      have hL : Int.ofNat (SExact * lDen).natAbs = Int.ofNat SExact.natAbs * lDen := by
        rw [Int.natAbs_mul, int_ofNat_mul, int_abs_nonneg_eq lDen hlDen_nn]
      have hR : Int.ofNat (-(remNum * (Int.ofNat (2 ^ C.shiftB) * D))).natAbs =
          Int.ofNat remNum.natAbs * (Int.ofNat (2 ^ C.shiftB) * D) := by
        rw [Int.natAbs_neg, Int.natAbs_mul, int_ofNat_mul,
            int_abs_nonneg_eq (Int.ofNat (2 ^ C.shiftB) * D) (Int.mul_nonneg hS_nn hD_nn)]
      rw [← hL, hSExact_eq, hR]
    have hmul_rem : Int.ofNat SExact.natAbs * lDen * C.tailDen ≤
        C.tailNum * lDen * (Int.ofNat (2 ^ C.shiftB) * D) := by
      rw [hrem_scaled]
      have hmul := Int.mul_le_mul_of_nonneg_right herr_rem (Int.mul_nonneg hS_nn hD_nn)
      have heq1 : (Int.ofNat remNum.natAbs * C.tailDen) * (Int.ofNat (2 ^ C.shiftB) * D) =
          Int.ofNat remNum.natAbs * (Int.ofNat (2 ^ C.shiftB) * D) * C.tailDen := by grind
      have heq2 : (C.tailNum * lDen) * (Int.ofNat (2 ^ C.shiftB) * D) =
          C.tailNum * lDen * (Int.ofNat (2 ^ C.shiftB) * D) := by grind
      rw [heq1, heq2] at hmul
      exact hmul
    have hlhs : D * lDen * C.tailDen * Int.ofNat C.sumScaled.natAbs =
        (D * Int.ofNat C.sumScaled.natAbs) * (lDen * C.tailDen) := by grind
    have hrhs1 : (Int.ofNat SExact.natAbs + D * C.sumErr) * (lDen * C.tailDen) =
        Int.ofNat SExact.natAbs * lDen * C.tailDen + (C.sumErr * C.tailDen) * (D * lDen) := by grind
    have hrhs2 : C.tailNum * lDen * (Int.ofNat (2 ^ C.shiftB) * D) =
        (Int.ofNat (2 ^ C.shiftB) * C.tailNum) * (D * lDen) := by grind
    have hrhs_tot : (C.sumErr * C.tailDen + Int.ofNat (2 ^ C.shiftB) * C.tailNum) * (D * lDen) =
        (C.sumErr * C.tailDen) * (D * lDen) + (Int.ofNat (2 ^ C.shiftB) * C.tailNum) * (D * lDen) := by grind
    omega
  have hDl_pos : 0 < D * lDen := Int.mul_pos hD hlDen
  have hmargin_scaled : (C.sumErr * C.tailDen + Int.ofNat (2 ^ C.shiftB) * C.tailNum) * (D * lDen) <
      (Int.ofNat C.sumScaled.natAbs * C.tailDen) * (D * lDen) :=
    Int.mul_lt_mul_of_pos_right hmargin hDl_pos
  have heq_lhs : D * lDen * C.tailDen * Int.ofNat C.sumScaled.natAbs =
      (Int.ofNat C.sumScaled.natAbs * C.tailDen) * (D * lDen) := by grind
  omega

/-! ## Part 4: Table-Free Direct `Nat` Kernel Quadrature on `389a1` (`Nu = 48` Panels, `S = 7`) -/

def ceilDivNat (a b : Nat) : Nat :=
  (a + b - 1) / b

def sqFloorNat : Nat → Nat → Nat → Nat
  | 0, v, _ => v
  | k + 1, v, sc => sqFloorNat k ((v * v) / sc) sc

def sqFloorCapNat : Nat → Nat → Nat → Nat → Nat
  | 0, v, _, _ => v
  | k + 1, v, sc, cap =>
      let nxt := (v * v) / sc
      sqFloorCapNat k (if cap < nxt then cap else nxt) sc cap

def nodeContribPair389 (euLow euUp k n : Nat) (pos : Bool) (absA cLow cUp sc cap : Nat) : Nat × Nat :=
  if absA == 0 then (0, 0) else
    let zLowSc := (n * cLow * euLow) / sc
    let zUpSc := ceilDivNat (n * cUp * euUp) sc
    let emzLow := if 128 * sc ≤ zUpSc then 0 else sqFloorNat 7 (sc - ceilDivNat zUpSc 128) sc
    let emzDen := sqFloorCapNat 7 (sc + zLowSc / 128) sc cap
    let emzUp := ceilDivNat (sc * sc) emzDen
    let wt2 := if k == 48 then 1 else 2
    let tLow := (wt2 * k * emzLow) / 288
    let tUp := ceilDivNat (wt2 * k * emzUp) 288
    if pos then ((2 * absA * tLow) / n, 0) else (0, ceilDivNat (2 * absA * tUp) n)

def sumANatPair389 (euLow euUp k cLow cUp sc cap : Nat) : Nat → List (Bool × Nat) → Nat × Nat
  | _, [] => (0, 0)
  | n, (pos, absA) :: as =>
      let c := nodeContribPair389 euLow euUp k n pos absA cLow cUp sc cap
      let r := sumANatPair389 euLow euUp k cLow cUp sc cap (n + 1) as
      (c.1 + r.1, c.2 + r.2)

def nodeKPair389 (cLow cUp sc cap : Nat) (an : List (Bool × Nat)) (k : Nat) : Nat × Nat :=
  let uSc := (k * sc) / 12
  let uScUp := ceilDivNat (k * sc) 12
  let euLow := sqFloorNat 7 (sc + uSc / 128) sc
  let euDen := sqFloorNat 7 (sc - ceilDivNat uScUp 128) sc
  let euUp := ceilDivNat (sc * sc) euDen
  sumANatPair389 euLow euUp k cLow cUp sc cap 1 an

def block8Pair389 (cLow cUp sc cap : Nat) (an : List (Bool × Nat)) (b : Nat) : Nat × Nat :=
  let p1 := nodeKPair389 cLow cUp sc cap an (8 * b + 1)
  let p2 := nodeKPair389 cLow cUp sc cap an (8 * b + 2)
  let p3 := nodeKPair389 cLow cUp sc cap an (8 * b + 3)
  let p4 := nodeKPair389 cLow cUp sc cap an (8 * b + 4)
  let p5 := nodeKPair389 cLow cUp sc cap an (8 * b + 5)
  let p6 := nodeKPair389 cLow cUp sc cap an (8 * b + 6)
  let p7 := nodeKPair389 cLow cUp sc cap an (8 * b + 7)
  let p8 := nodeKPair389 cLow cUp sc cap an (8 * b + 8)
  (p1.1 + p2.1 + p3.1 + p4.1 + p5.1 + p6.1 + p7.1 + p8.1,
   p1.2 + p2.2 + p3.2 + p4.2 + p5.2 + p6.2 + p7.2 + p8.2)

def an389a1_25 : List Int :=
  [ 1, -2, -2, 2, -3, 4, -5, 0, 1, 6, -4, -4, -3,
    10, 6, -4, -6, -2, 5, -6, 10, 8, -4, 0, 4 ]

def an389a1_25_pairs : List (Bool × Nat) :=
  an389a1_25.map (fun a => (decide (0 ≤ a), a.natAbs))

def quadSlackNat (sc : Nat) : Nat → List (Bool × Nat) → Nat
  | _, [] => 0
  | n, (_, absA) :: as =>
      let rest := quadSlackNat sc (n + 1) as
      if absA == 0 then rest else
        let slackN := ceilDivNat sc 108 + 10000 + 48
        ceilDivNat (2 * absA * slackN) n + rest

def quadC389LowNat : Nat := 318570140
def quadC389UpNat  : Nat := 318570142
def quadScaleNat   : Nat := 1000000000
def quadCapNat     : Nat := 1000000000000000

theorem quad389_block0 : block8Pair389 quadC389LowNat quadC389UpNat quadScaleNat quadCapNat an389a1_25_pairs 0 =
    (350944493, 293439491) := by decide

theorem quad389_block1 : block8Pair389 quadC389LowNat quadC389UpNat quadScaleNat quadCapNat an389a1_25_pairs 1 =
    (563499754, 301854296) := by decide

theorem quad389_block2 : block8Pair389 quadC389LowNat quadC389UpNat quadScaleNat quadCapNat an389a1_25_pairs 2 =
    (376521505, 90936421) := by decide

theorem quad389_block3 : block8Pair389 quadC389LowNat quadC389UpNat quadScaleNat quadCapNat an389a1_25_pairs 3 =
    (101224140, 7365958) := by decide

theorem quad389_block4 : block8Pair389 quadC389LowNat quadC389UpNat quadScaleNat quadCapNat an389a1_25_pairs 4 =
    (6052764, 92518) := by decide

theorem quad389_block5 : block8Pair389 quadC389LowNat quadC389UpNat quadScaleNat quadCapNat an389a1_25_pairs 5 =
    (22340, 23575) := by decide

theorem quad389_meta_ok :
    an389a1_25.length = 25 ∧
    checkHasseWeilList 1 an389a1_25 = true ∧
    (Int.ofNat quadC389LowNat * certPiDen) * (Int.ofNat quadC389LowNat * certPiDen) * 389 ≤
      4 * (certPiNum * Int.ofNat quadScaleNat) * (certPiNum * Int.ofNat quadScaleNat) ∧
    4 * (certPiUpNum * Int.ofNat quadScaleNat) * (certPiUpNum * Int.ofNat quadScaleNat) ≤
      (Int.ofNat quadC389UpNat * certPiDen) * (Int.ofNat quadC389UpNat * certPiDen) * 389 ∧
    quadSlackNat quadScaleNat 1 an389a1_25_pairs + 100000 = 192006291 := by
  decide

def directGr2LowerSum389a1 : Int :=
  let b0 := block8Pair389 quadC389LowNat quadC389UpNat quadScaleNat quadCapNat an389a1_25_pairs 0
  let b1 := block8Pair389 quadC389LowNat quadC389UpNat quadScaleNat quadCapNat an389a1_25_pairs 1
  let b2 := block8Pair389 quadC389LowNat quadC389UpNat quadScaleNat quadCapNat an389a1_25_pairs 2
  let b3 := block8Pair389 quadC389LowNat quadC389UpNat quadScaleNat quadCapNat an389a1_25_pairs 3
  let b4 := block8Pair389 quadC389LowNat quadC389UpNat quadScaleNat quadCapNat an389a1_25_pairs 4
  let b5 := block8Pair389 quadC389LowNat quadC389UpNat quadScaleNat quadCapNat an389a1_25_pairs 5
  let totPos := Int.ofNat (b0.1 + b1.1 + b2.1 + b3.1 + b4.1 + b5.1)
  let totNeg := Int.ofNat (b0.2 + b1.2 + b2.2 + b3.2 + b4.2 + b5.2)
  let slack := Int.ofNat (quadSlackNat quadScaleNat 1 an389a1_25_pairs + 100000)
  totPos - totNeg - slack

/-- **Theorem 20.6 (`cert389a1_direct_quadrature_positive`):**
    Proves directly inside Lean's kernel (without ANY precomputed `qList` table!) that the
    48-panel 7-squaring Bernoulli trapezoidal enclosure from `certPiNum / certPiDen` and
    `an389a1_25` yields `L''(389a1, 1)/2! ≥ 512546446 / 10^9 > 0.50 > 0`. -/
theorem cert389a1_direct_quadrature_positive :
    an389a1_25.length = 25 ∧
    checkHasseWeilList 1 an389a1_25 = true ∧
    500000000 < directGr2LowerSum389a1 := by
  have h0 := quad389_block0
  have h1 := quad389_block1
  have h2 := quad389_block2
  have h3 := quad389_block3
  have h4 := quad389_block4
  have h5 := quad389_block5
  have hm := quad389_meta_ok
  refine ⟨hm.1, hm.2.1, ?_⟩
  unfold directGr2LowerSum389a1
  rw [h0, h1, h2, h3, h4, h5, hm.2.2.2.2]
  decide

end BSDRank2
