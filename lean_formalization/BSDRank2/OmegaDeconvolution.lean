/-
  BSDRank2/OmegaDeconvolution.lean
  ================================
  Author: Mus'ab Banat (Independent Researcher, ORCID 0000-0001-9132-3849)

  Phase IX Track 3 — General Pure Lean 4.36.0 Theory of `ω_n(T)` Deconvolution
  and Higher-Rank Strong p-adic BSD Separation.
  Zero Mathlib, zero `sorry`, zero `admit`, zero `Lean.ofReduceBool`,
  zero `Lean.trustCompiler`, zero custom axioms.

  Note: Because Lean 4.36.0 `Init` (without Mathlib) does not define `Nat.choose`
  or `Nat.factorial`, we define `BSDRank2.natChoose` (standard Pascal recursion)
  and `BSDRank2.omegaFact` inside `namespace BSDRank2` without polluting `Nat`,
  and prove the universal bridge `v7BinomNat_eq_natChoose : v7BinomNat n k = natChoose n k`
  linking directly to the executable checker in `HigherRankStrongBSDCAP.lean`.

  Contents:
    1. Pure-`Init` primality, `natChoose`, `omegaFact`, and `v7BinomNat` bridge:
       - `choose_one_right_nat`, `succ_mul_choose_eq`, `choose_mul_eq`
       - `choose_succ_right_eq`, `v7BinomNat_eq_natChoose`
       - `factorial_mul_choose_eq_descFact`, `descFact_prime_pow_sub_congr`
    2. `ω_m(T) = (1 + T)^(p^m) - 1` deconvolution & linear cancellation:
       - `omega_deconv_kills_linear_term` (exact)
       - `omega_deconv_kills_linear_term_mod` (mod `p^(m+1)`)
    3. Exact `p`-adic divisibility of `natChoose (p^m) k`:
       - `choose_prime_pow_dvd_of_lt`: `p^m ∣ natChoose (p^m) k` for all `1 ≤ k < p`
       - `omega_deconv_invariant_of_lt`: `c_r (mod p^m)` invariant when `1 ≤ r < p`
       - `choose_prime_pow_at_p_mod_prime_pow`: `natChoose (p^m) p % p^m = p^(m - 1)`
       - `choose_prime_pow_at_p_val`: `p^(m-1) ∣ natChoose (p^m) p ∧ ¬ (p^m ∣ natChoose (p^m) p)`
    4. Exact leading-coefficient restoration & sharpness at `r = p`:
       - `deconv_restores_exact_leading_coeff` (both `r < p` and `r = p`)
       - `deconv_at_p_ambiguous_without_m1`
    5. Higher-rank strong p-adic BSD separation (using `symplectic_sha_valuation_even`):
       - `strong_pbsd_double_zero_vs_sha_separation`
       - Concrete instantiations on `709a1@7`, `24546a1@5`, `234446a1@7`, `19047851a1@5`
         (directly linking `pRegV7_*` and `pbsdV7_*` kernel certificates).
-/

import BSDRank2.CasselsTatePairing
import BSDRank2.HigherRankStrongBSDCAP
import BSD2.Core

namespace BSDRank2

/-! ## Part 1: Pure-`Init` Binomial, Factorial & Primality Helpers -/

/-- Standard binomial coefficient `C(n, k)` by Pascal's recursion. -/
def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

/-- Standard factorial `k!`. -/
def omegaFact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * omegaFact k

theorem isPrime_ge_two {p : Nat} (hp : BSD2.IsPrime p) : 2 ≤ p := hp.1

theorem isPrime_pos {p : Nat} (hp : BSD2.IsPrime p) : 0 < p := by
  have := hp.1; omega

theorem isPrime_not_dvd_of_lt {p k : Nat} (hk1 : 1 ≤ k) (hkp : k < p) :
    ¬ (p ∣ k) := by
  intro hdvd
  have hle : p ≤ k := Nat.le_of_dvd (by omega) hdvd
  omega

theorem coprime_of_isPrime_of_not_dvd {p k : Nat} (hp : BSD2.IsPrime p) (hnd : ¬ (p ∣ k)) :
    Nat.Coprime p k := by
  have hg_dvd_p : Nat.gcd p k ∣ p := Nat.gcd_dvd_left p k
  have hg_le_p : Nat.gcd p k ≤ p := Nat.le_of_dvd (isPrime_pos hp) hg_dvd_p
  rcases hp.2 (Nat.gcd p k) (by omega) hg_dvd_p with h1 | hpeq
  · exact h1
  · exfalso
    apply hnd
    rw [← hpeq]
    exact Nat.gcd_dvd_right p k

theorem coprime_pow_left_nat {a b : Nat} (m : Nat) (h : Nat.Coprime a b) :
    Nat.Coprime (a ^ m) b := by
  induction m with
  | zero => simp [Nat.pow_zero]
  | succ m ih =>
    rw [Nat.pow_succ]
    exact Nat.Coprime.mul_left ih h

theorem isPrime_dvd_mul {p a b : Nat} (hp : BSD2.IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr ((coprime_of_isPrime_of_not_dvd hp ha).dvd_of_dvd_mul_left h)

theorem isPrime_not_dvd_natFact {p k : Nat} (hp : BSD2.IsPrime p) (hk : k < p) :
    ¬ (p ∣ omegaFact k) := by
  induction k with
  | zero =>
    intro h
    have hle : p ≤ 1 := Nat.le_of_dvd (by decide) h
    have := hp.1
    omega
  | succ k ih =>
    intro h
    rw [omegaFact] at h
    rcases isPrime_dvd_mul hp h with h1 | h2
    · exact isPrime_not_dvd_of_lt (by omega) hk h1
    · exact ih (by omega) h2

theorem int_dvd_of_prime_dvd_mul_nat {p a : Nat} {z : Int} (hp : BSD2.IsPrime p)
    (h : (p : Int) ∣ (a : Int) * z) (hnd : ¬ (p ∣ a)) : (p : Int) ∣ z := by
  have hnat : p ∣ ((a : Int) * z).natAbs := by
    obtain ⟨q, hq⟩ := h
    refine ⟨q.natAbs, ?_⟩
    have := congrArg Int.natAbs hq
    simpa [Int.natAbs_mul] using this
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hnat
  rcases isPrime_dvd_mul hp hnat with ha | hz
  · exact False.elim (hnd ha)
  · obtain ⟨q, hq⟩ := hz
    rcases Int.natAbs_eq z with hpos | hneg
    · refine ⟨(q : Int), ?_⟩
      rw [hpos, hq, Int.natCast_mul]
    · refine ⟨-(q : Int), ?_⟩
      rw [hneg, hq, Int.natCast_mul]
      grind

theorem isPrime_odd_of_gt_two {p : Nat} (hp : BSD2.IsPrime p) (hgt : 2 < p) : p % 2 = 1 := by
  rcases (by omega : p % 2 = 0 ∨ p % 2 = 1) with hev | hodd
  · exfalso
    have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero hev
    rcases hp.2 2 (by omega) hdvd with h1 | h2
    · omega
    · omega
  · exact hodd

theorem prime_dvd_neg_one_pow_pred_sub_one {p : Nat} (hp : BSD2.IsPrime p) :
    (p : Int) ∣ ((-1 : Int) ^ (p - 1) - 1) := by
  by_cases h2 : p = 2
  · subst h2
    exact ⟨-1, by decide⟩
  · have hgt : 2 < p := by have := hp.1; omega
    have hodd : p % 2 = 1 := isPrime_odd_of_gt_two hp hgt
    have heven : ∃ q : Nat, p - 1 = 2 * q := ⟨(p - 1) / 2, by omega⟩
    obtain ⟨q, hq⟩ := heven
    rw [hq, Int.pow_mul]
    have hsq : ((-1 : Int) ^ 2) = 1 := by decide
    rw [hsq, Int.one_pow]
    exact ⟨0, by simp⟩

theorem prime_pow_pos {p : Nat} (hp : BSD2.IsPrime p) (m : Nat) : 0 < p ^ m :=
  Nat.pow_pos (isPrime_pos hp)

theorem dvd_mul_sub_mul_int {d a a' b b' : Int} (ha : d ∣ a - a') (hb : d ∣ b - b') :
    d ∣ a * b - a' * b' := by
  obtain ⟨qa, hqa⟩ := ha
  obtain ⟨qb, hqb⟩ := hb
  refine ⟨qa * b + a' * qb, ?_⟩
  have h1 : a = a' + d * qa := by omega
  have h2 : b = b' + d * qb := by omega
  rw [h1, h2]
  grind

theorem dvd_sub_of_mod_eq_int {d a b : Int} (h : a % d = b % d) : d ∣ a - b := by
  have hm : (a - b) % d = 0 := by
    rw [Int.sub_emod, h]
    simp
  exact Int.dvd_of_emod_eq_zero hm

theorem mod_eq_of_dvd_sub_int {d a b : Int} (h : d ∣ a - b) : a % d = b % d := by
  obtain ⟨q, hq⟩ := h
  have ha : a = b + d * q := by omega
  rw [ha, Int.add_mul_emod_self_left]

/-! ### Binomial identities & `v7BinomNat` bridge -/

theorem natChoose_zero_right (n : Nat) : natChoose n 0 = 1 := by
  cases n <;> rfl

theorem natChoose_eq_zero_of_lt {n k : Nat} (h : n < k) : natChoose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n' ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [natChoose]
      rw [ih (by omega), ih (by omega)]

theorem choose_one_right_nat (n : Nat) : natChoose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [natChoose, natChoose_zero_right, ih]
    omega

theorem succ_mul_choose_eq (m j : Nat) :
    (j + 1) * natChoose (m + 1) (j + 1) = (m + 1) * natChoose m j := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j' =>
      rw [natChoose_eq_zero_of_lt (by omega : 0 + 1 < j' + 1 + 1),
          natChoose_eq_zero_of_lt (by omega : 0 < j' + 1)]
      simp
  | succ m' ih =>
    cases j with
    | zero =>
      rw [choose_one_right_nat, natChoose_zero_right]
      simp
    | succ j' =>
      change (j' + 2) * (natChoose (m' + 1) (j' + 1) + natChoose (m' + 1) (j' + 2)) =
        (m' + 2) * (natChoose m' j' + natChoose m' (j' + 1))
      rw [Nat.mul_add]
      have h1 : (j' + 2) * natChoose (m' + 1) (j' + 1) =
          (j' + 1) * natChoose (m' + 1) (j' + 1) + natChoose (m' + 1) (j' + 1) := by
        grind
      rw [h1, ih j', ih (j' + 1)]
      have hdef : natChoose (m' + 1) (j' + 1) = natChoose m' j' + natChoose m' (j' + 1) := rfl
      rw [hdef]
      grind

theorem choose_mul_eq (n k : Nat) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    k * natChoose n k = n * natChoose (n - 1) (k - 1) := by
  cases n with
  | zero => omega
  | succ m =>
    cases k with
    | zero => omega
    | succ j =>
      exact succ_mul_choose_eq m j

theorem choose_succ_right_eq (n i : Nat) :
    natChoose n (i + 1) * (i + 1) = natChoose n i * (n - i) := by
  induction n generalizing i with
  | zero =>
    change 0 * (i + 1) = natChoose 0 i * (0 - i)
    simp
  | succ n' ih =>
    cases i with
    | zero =>
      rw [choose_one_right_nat, natChoose_zero_right]
      simp
    | succ i' =>
      change (natChoose n' (i' + 1) + natChoose n' (i' + 2)) * (i' + 2) =
        (natChoose n' i' + natChoose n' (i' + 1)) * (n' + 1 - (i' + 1))
      rw [Nat.add_mul]
      have h1 : natChoose n' (i' + 1) * (i' + 2) =
          natChoose n' (i' + 1) * (i' + 1) + natChoose n' (i' + 1) := by
        grind
      rw [h1, ih i', ih (i' + 1)]
      by_cases hle : i' + 1 ≤ n'
      · have hs : n' + 1 - (i' + 1) = (n' - (i' + 1)) + 1 := by omega
        have hs0 : n' - i' = (n' - (i' + 1)) + 1 := by omega
        rw [hs, hs0]
        grind
      · have hlt : n' < i' + 1 := by omega
        have hs0 : n' - i' = 0 := by omega
        have hs1 : n' + 1 - (i' + 1) = 0 := by omega
        rw [natChoose_eq_zero_of_lt hlt, hs0, hs1]
        simp

/-- Universal bridge proving `HigherRankStrongBSDCAP.v7BinomNat` computes `natChoose`
    exactly for all `n, k : Nat`. -/
theorem v7BinomNat_go_eq (n k : Nat) :
    ∀ fuel i : Nat, i + fuel = k →
      v7BinomNat.go n k i (natChoose n i) fuel = natChoose n k := by
  intro fuel
  induction fuel with
  | zero =>
    intro i hi
    have hik : i = k := by omega
    subst hik
    rfl
  | succ f ih =>
    intro i hi
    unfold v7BinomNat.go
    have hlt : ¬ (i >= k) := by omega
    rw [ite_eq_right hlt]
    have hstep : natChoose n i * (n - i) / (i + 1) = natChoose n (i + 1) := by
      rw [← choose_succ_right_eq n i]
      exact Nat.mul_div_cancel (natChoose n (i + 1)) (Nat.succ_pos i)
    rw [hstep]
    exact ih (i + 1) (by omega)

theorem v7BinomNat_eq_natChoose (n k : Nat) : v7BinomNat n k = natChoose n k := by
  unfold v7BinomNat
  simpa [natChoose_zero_right] using v7BinomNat_go_eq n k k 0 (by omega)

/-- Descending factorial `n * (n - 1) * ... * (n - k + 1)` aligned with Pascal recursion. -/
def descFact : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, j + 1 => (n + 1) * descFact n j

/-- Rising factorial `t * (t + 1) * ... * (t + k - 1)`. -/
def risingFact : Nat → Nat → Nat
  | _, 0 => 1
  | t, j + 1 => t * risingFact (t + 1) j

theorem factorial_mul_choose_eq_descFact (n k : Nat) :
    omegaFact k * natChoose n k = descFact n k := by
  induction k generalizing n with
  | zero => simp [descFact, omegaFact, natChoose_zero_right]
  | succ j ih =>
    cases n with
    | zero => simp [descFact, natChoose]
    | succ m =>
      rw [omegaFact, descFact]
      have hassoc : (j + 1) * omegaFact j * natChoose (m + 1) (j + 1) =
          omegaFact j * ((j + 1) * natChoose (m + 1) (j + 1)) := by grind
      rw [hassoc, succ_mul_choose_eq m j]
      have hassoc2 : omegaFact j * ((m + 1) * natChoose m j) =
          (m + 1) * (omegaFact j * natChoose m j) := by grind
      rw [hassoc2, ih m]

theorem risingFact_succ_right (t j : Nat) :
    risingFact t (j + 1) = risingFact t j * (t + j) := by
  induction j generalizing t with
  | zero => simp [risingFact]
  | succ j' ih =>
    calc risingFact t (j' + 2)
        = t * risingFact (t + 1) (j' + 1) := rfl
      _ = t * (risingFact (t + 1) j' * (t + 1 + j')) := by rw [ih (t + 1)]
      _ = (t * risingFact (t + 1) j') * (t + (j' + 1)) := by grind
      _ = risingFact t (j' + 1) * (t + (j' + 1)) := rfl

theorem risingFact_one_eq_natFact (k : Nat) :
    risingFact 1 k = omegaFact k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [risingFact_succ_right, ih, omegaFact]
    grind

theorem descFact_prime_pow_sub_congr (p m : Nat) (hm : 1 ≤ m) :
    ∀ k t : Nat, t + k ≤ p ^ m →
      (p : Int) ∣ (descFact (p ^ m - t) k : Int) - (-1 : Int) ^ k * (risingFact t k : Int) := by
  have hp_dvd_pm : (p : Int) ∣ ((p ^ m : Nat) : Int) := by
    have hnat : p ∣ p ^ m := by
      refine ⟨p ^ (m - 1), ?_⟩
      conv => lhs; rw [← Nat.sub_add_cancel hm, Nat.pow_succ, Nat.mul_comm]
    exact Int.natCast_dvd_natCast.mpr hnat
  intro k
  induction k with
  | zero =>
    intro t _
    exact ⟨0, by simp [descFact, risingFact]⟩
  | succ j ih =>
    intro t hle
    have hstep : p ^ m - t = (p ^ m - (t + 1)) + 1 := by omega
    rw [hstep, descFact, risingFact]
    have hcast_l : ((((p ^ m - (t + 1)) + 1) * descFact (p ^ m - (t + 1)) j : Nat) : Int) =
        ((p ^ m - t : Nat) : Int) * (descFact (p ^ m - (t + 1)) j : Int) := by
      rw [← hstep]
      exact Int.natCast_mul _ _
    rw [hcast_l]
    have hcast_r : (-1 : Int) ^ (j + 1) * ((t * risingFact (t + 1) j : Nat) : Int) =
        (-(t : Int)) * ((-1 : Int) ^ j * (risingFact (t + 1) j : Int)) := by
      rw [Int.pow_succ, Int.natCast_mul]
      grind
    rw [hcast_r]
    apply dvd_mul_sub_mul_int
    · have hdiff : ((p ^ m - t : Nat) : Int) - (-(t : Int)) = ((p ^ m : Nat) : Int) := by
        omega
      rw [hdiff]
      exact hp_dvd_pm
    · exact ih (t + 1) (by omega)

/-! ## Part 2: `ω_m(T)` Deconvolution & Linear-Term Cancellation -/

/-- Deconvolving `q0 * ω_m(T)` where `ω_m(T) = (1 + T)^(p^m) - 1` has `T^j` coefficient
    `natChoose (p^m) j` for `j ≥ 1`. -/
def omegaDeconv (c : Nat → Int) (p m : Nat) (q0 : Int) (j : Nat) : Int :=
  c j - q0 * (natChoose (p ^ m) j : Int)

/-- **Theorem (`omega_deconv_kills_linear_term`):**
    For any coefficient sequence `c : Nat → Int`, base `p`, level `m`, and shift `q0`,
    subtracting `q0 * natChoose (p^m) j` kills the linear term `j = 1` identically
    whenever `c 1 = q0 * p^m`. -/
theorem omega_deconv_kills_linear_term (c : Nat → Int) (p m : Nat) (q0 : Int)
    (h1 : c 1 = q0 * ((p ^ m : Nat) : Int)) :
    omegaDeconv c p m q0 1 = 0 := by
  unfold omegaDeconv
  rw [choose_one_right_nat, h1]
  omega

/-- **Theorem (`omega_deconv_kills_linear_term_mod`):**
    Modular version of linear-term cancellation: if `c 1 ≡ q0 * p^m (mod p^(m+1))`,
    then `p^(m+1) ∣ omegaDeconv c p m q0 1`. -/
theorem omega_deconv_kills_linear_term_mod (c : Nat → Int) (p m : Nat) (q0 : Int)
    (hmod : c 1 % ((p ^ (m + 1) : Nat) : Int) =
      (q0 * ((p ^ m : Nat) : Int)) % ((p ^ (m + 1) : Nat) : Int)) :
    ((p ^ (m + 1) : Nat) : Int) ∣ omegaDeconv c p m q0 1 := by
  unfold omegaDeconv
  rw [choose_one_right_nat]
  exact dvd_sub_of_mod_eq_int hmod

/-! ## Part 3: Exact `p`-adic Valuation of `natChoose (p^m) k` (`k < p` vs `k = p`) -/

/-- **Theorem (`choose_prime_pow_dvd_of_lt`):**
    For every prime `p`, level `m : Nat`, and index `1 ≤ k < p`,
    `p^m ∣ natChoose (p^m) k`.
    Universally guarantees that whenever rank `r < p`, the `ω_m(T)` term leaves
    `c_r (mod p^m)` completely invariant. -/
theorem choose_prime_pow_dvd_of_lt {p m k : Nat} (hp : BSD2.IsPrime p)
    (hk1 : 1 ≤ k) (hkp : k < p) :
    p ^ m ∣ natChoose (p ^ m) k := by
  have hpm_pos : 1 ≤ p ^ m := prime_pow_pos hp m
  have habs : k * natChoose (p ^ m) k = p ^ m * natChoose (p ^ m - 1) (k - 1) :=
    choose_mul_eq (p ^ m) k hpm_pos hk1
  have hdvd_mul : p ^ m ∣ k * natChoose (p ^ m) k := by
    rw [habs]
    exact Nat.dvd_mul_right (p ^ m) (natChoose (p ^ m - 1) (k - 1))
  have hcop : Nat.Coprime (p ^ m) k :=
    coprime_pow_left_nat m (coprime_of_isPrime_of_not_dvd hp (isPrime_not_dvd_of_lt hk1 hkp))
  exact hcop.dvd_of_dvd_mul_left hdvd_mul

/-- **Corollary (`omega_deconv_invariant_of_lt`):**
    When `1 ≤ r < p`, `ω_m(T)` deconvolution leaves `c_r` invariant modulo `p^m`. -/
theorem omega_deconv_invariant_of_lt (c : Nat → Int) {p m r : Nat} (q0 : Int)
    (hp : BSD2.IsPrime p) (hr1 : 1 ≤ r) (hrp : r < p) :
    ((p ^ m : Nat) : Int) ∣ (omegaDeconv c p m q0 r - c r) := by
  obtain ⟨u, hu⟩ := choose_prime_pow_dvd_of_lt hp hr1 hrp (m := m)
  refine ⟨-q0 * (u : Int), ?_⟩
  unfold omegaDeconv
  rw [hu, Int.natCast_mul]
  grind

/-- Exact factorization: `natChoose (p^m) p = p^(m-1) * natChoose (p^m - 1) (p - 1)`. -/
theorem choose_prime_pow_at_p_eq {p m : Nat} (hp : BSD2.IsPrime p) (hm : 1 ≤ m) :
    natChoose (p ^ m) p = p ^ (m - 1) * natChoose (p ^ m - 1) (p - 1) := by
  have hp_pos : 0 < p := isPrime_pos hp
  have hpm_pos : 1 ≤ p ^ m := prime_pow_pos hp m
  have habs : p * natChoose (p ^ m) p = p ^ m * natChoose (p ^ m - 1) (p - 1) :=
    choose_mul_eq (p ^ m) p hpm_pos (by omega)
  have hpm_split : p ^ m = p * p ^ (m - 1) := by
    conv => lhs; rw [← Nat.sub_add_cancel hm, Nat.pow_succ, Nat.mul_comm]
  have hmul : p * natChoose (p ^ m) p = p * (p ^ (m - 1) * natChoose (p ^ m - 1) (p - 1)) := by
    rw [habs, hpm_split, Nat.mul_assoc]
  exact Nat.eq_of_mul_eq_mul_left hp_pos hmul

/-- Sharp unit congruence: `natChoose (p^m - 1) (p - 1) % p = 1` for every prime `p`, `m ≥ 1`. -/
theorem choose_prime_pow_pred_mod_prime {p m : Nat} (hp : BSD2.IsPrime p) (hm : 1 ≤ m) :
    natChoose (p ^ m - 1) (p - 1) % p = 1 := by
  have hp2 : 2 ≤ p := hp.1
  have hpm_ge_p : p ≤ p ^ m := by
    calc p = p ^ 1 := (Nat.pow_one p).symm
      _ ≤ p ^ m := Nat.pow_le_pow_right (by omega) hm
  have hdesc := descFact_prime_pow_sub_congr p m hm (p - 1) 1 (by omega)
  rw [risingFact_one_eq_natFact, ← factorial_mul_choose_eq_descFact] at hdesc
  have hsign : (p : Int) ∣ ((-1 : Int) ^ (p - 1) - 1) * (omegaFact (p - 1) : Int) :=
    Int.dvd_mul_of_dvd_left (prime_dvd_neg_one_pow_pred_sub_one hp)
  have hcomb : (p : Int) ∣
      (omegaFact (p - 1) : Int) * ((natChoose (p ^ m - 1) (p - 1) : Int) - 1) := by
    have hsum : (omegaFact (p - 1) : Int) * ((natChoose (p ^ m - 1) (p - 1) : Int) - 1) =
        (((omegaFact (p - 1) * natChoose (p ^ m - 1) (p - 1) : Nat) : Int) -
          (-1 : Int) ^ (p - 1) * (omegaFact (p - 1) : Int)) +
        ((-1 : Int) ^ (p - 1) - 1) * (omegaFact (p - 1) : Int) := by
      rw [Int.natCast_mul]
      grind
    rw [hsum]
    exact Int.dvd_add hdesc hsign
  have hnd : ¬ (p ∣ omegaFact (p - 1)) := isPrime_not_dvd_natFact hp (by omega)
  have hdvd_sub : (p : Int) ∣ (natChoose (p ^ m - 1) (p - 1) : Int) - 1 :=
    int_dvd_of_prime_dvd_mul_nat hp hcomb hnd
  have hmod_int : (natChoose (p ^ m - 1) (p - 1) : Int) % (p : Int) = (1 : Int) % (p : Int) :=
    mod_eq_of_dvd_sub_int hdvd_sub
  have h1_mod : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1_mod] at hmod_int
  have hnat : ((natChoose (p ^ m - 1) (p - 1) % p : Nat) : Int) = 1 := by
    rw [Int.natCast_emod]
    exact hmod_int
  omega

/-- **Theorem (`choose_prime_pow_at_p_mod_prime_pow`):**
    For every prime `p` and level `m ≥ 1`,
    `natChoose (p^m) p % p^m = p^(m - 1)`.
    In particular, at `p = 5, m = 3` (`19047851a1@5`), `natChoose 125 5 % 125 = 25`
    (and `v7BinomNat 125 5 % 125 = 25` by `v7BinomNat_eq_natChoose`). -/
theorem choose_prime_pow_at_p_mod_prime_pow {p m : Nat} (hp : BSD2.IsPrime p) (hm : 1 ≤ m) :
    natChoose (p ^ m) p % p ^ m = p ^ (m - 1) := by
  have hfac := choose_prime_pow_at_p_eq hp hm
  have hunit : natChoose (p ^ m - 1) (p - 1) % p = 1 := choose_prime_pow_pred_mod_prime hp hm
  have hq : natChoose (p ^ m - 1) (p - 1) = p * (natChoose (p ^ m - 1) (p - 1) / p) + 1 := by
    have := Nat.div_add_mod (natChoose (p ^ m - 1) (p - 1)) p
    omega
  have hpm_split : p ^ m = p ^ (m - 1) * p := by
    conv => lhs; rw [← Nat.sub_add_cancel hm, Nat.pow_succ]
  rw [hfac, hq, hpm_split, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
  rw [Nat.add_comm, Nat.add_mul_mod_self_left]
  have hlt : p ^ (m - 1) < p ^ (m - 1) * p := by
    have hpos : 0 < p ^ (m - 1) := prime_pow_pos hp (m - 1)
    have hp2 : 2 ≤ p := hp.1
    have h2 : p ^ (m - 1) * 1 < p ^ (m - 1) * p := Nat.mul_lt_mul_of_pos_left (by omega) hpos
    simpa [Nat.mul_one] using h2
  exact Nat.mod_eq_of_lt hlt

/-- **Theorem (`choose_prime_pow_at_p_val`):**
    For every prime `p` (so `p ≥ 2`) and level `m ≥ 1`:
    `p^(m - 1) ∣ natChoose (p^m) p ∧ ¬ (p^m ∣ natChoose (p^m) p)`.
    Explains rigorously why `r = p` (such as `19047851a1@5`) suffers a sharp `p^(m-1)` shift,
    never `p^m`. -/
theorem choose_prime_pow_at_p_val {p m : Nat} (hp : BSD2.IsPrime p) (hm : 1 ≤ m) :
    p ^ (m - 1) ∣ natChoose (p ^ m) p ∧ ¬ (p ^ m ∣ natChoose (p ^ m) p) := by
  constructor
  · rw [choose_prime_pow_at_p_eq hp hm]
    exact Nat.dvd_mul_right _ _
  · intro hdvd
    have hmod0 : natChoose (p ^ m) p % p ^ m = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hmodp : natChoose (p ^ m) p % p ^ m = p ^ (m - 1) :=
      choose_prime_pow_at_p_mod_prime_pow hp hm
    have hpos : 0 < p ^ (m - 1) := prime_pow_pos hp (m - 1)
    omega

/-! ## Part 4: Exact Leading-Coefficient Restoration & `p`-adic Valuation Preservation -/

/-- Exact integer `p`-adic valuation predicate: `p^v ∣ x` and `¬ (p^(v+1) ∣ x)`. -/
def HasIntPadicVal (p : Nat) (x : Int) (v : Nat) : Prop :=
  ((p ^ v : Nat) : Int) ∣ x ∧ ¬ (((p ^ (v + 1) : Nat) : Int) ∣ x)

theorem pow_dvd_pow_of_le_int (p : Nat) {a b : Nat} (h : a ≤ b) :
    ((p ^ a : Nat) : Int) ∣ ((p ^ b : Nat) : Int) :=
  Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p h)

theorem hasIntPadicVal_of_dvd_sub {p k v : Nat} {x y : Int} (hp : BSD2.IsPrime p)
    (hx : HasIntPadicVal p x v) (hvk : v < k) (hdiff : ((p ^ k : Nat) : Int) ∣ x - y) :
    HasIntPadicVal p y v ∧
      ((p ^ (k - v) : Nat) : Int) ∣ (x / ((p ^ v : Nat) : Int) - y / ((p ^ v : Nat) : Int)) := by
  have hdvd_v : ((p ^ v : Nat) : Int) ∣ x - y :=
    Int.dvd_trans (pow_dvd_pow_of_le_int p (by omega)) hdiff
  have hdvd_v1 : ((p ^ (v + 1) : Nat) : Int) ∣ x - y :=
    Int.dvd_trans (pow_dvd_pow_of_le_int p (by omega)) hdiff
  have hy_v : ((p ^ v : Nat) : Int) ∣ y := by
    have hy_eq : y = x - (x - y) := by omega
    rw [hy_eq]
    exact Int.dvd_sub hx.1 hdvd_v
  have hy_nv1 : ¬ (((p ^ (v + 1) : Nat) : Int) ∣ y) := by
    intro h
    apply hx.2
    have hx_eq : x = (x - y) + y := by omega
    rw [hx_eq]
    exact Int.dvd_add hdvd_v1 h
  refine ⟨⟨hy_v, hy_nv1⟩, ?_⟩
  obtain ⟨qx, hqx⟩ := hx.1
  obtain ⟨qy, hqy⟩ := hy_v
  obtain ⟨t, ht⟩ := hdiff
  have hpv_ne : ((p ^ v : Nat) : Int) ≠ 0 := by
    have := prime_pow_pos hp v; omega
  have hx_div : x / ((p ^ v : Nat) : Int) = qx := by
    rw [hqx, Int.mul_ediv_cancel_left qx hpv_ne]
  have hy_div : y / ((p ^ v : Nat) : Int) = qy := by
    rw [hqy, Int.mul_ediv_cancel_left qy hpv_ne]
  rw [hx_div, hy_div]
  have hsplit : ((p ^ k : Nat) : Int) = ((p ^ v : Nat) : Int) * ((p ^ (k - v) : Nat) : Int) := by
    have hn : p ^ k = p ^ v * p ^ (k - v) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    rw [hn, Int.natCast_mul]
  have hmul_eq : ((p ^ v : Nat) : Int) * (qx - qy) =
      ((p ^ v : Nat) : Int) * (((p ^ (k - v) : Nat) : Int) * t) := by
    calc ((p ^ v : Nat) : Int) * (qx - qy)
        = x - y := by rw [hqx, hqy]; grind
      _ = ((p ^ k : Nat) : Int) * t := ht
      _ = ((p ^ v : Nat) : Int) * (((p ^ (k - v) : Nat) : Int) * t) := by rw [hsplit]; grind
  exact ⟨t, Int.eq_of_mul_eq_mul_left hpv_ne hmul_eq⟩

/-- **Theorem (`deconv_restores_exact_leading_coeff`):**
    Suppose `c_true r ≡ c_raw r + m1 * natChoose (p^m) r (mod p^(m+1))` and
    `HasIntPadicVal p (c_true r) v_L` with `v_L < m`. Then:
    1. When `1 ≤ r < p`, `c_true r ≡ c_raw r (mod p^m)` automatically, so `c_raw r`
       preserves the exact valuation `v_L` and leading unit mod `p^(m - v_L)`.
    2. When `r = p` and `m ≥ 1`, `c_true p ≡ c_raw p (mod p^(m-1))` unconditionally,
       AND for ANY representative `m1'` with `m1' ≡ m1 (mod p)`, deconvolution
       uniquely restores `c_true p (mod p^m)` (preserving `v_L` and leading unit
       mod `p^(m - v_L)`). -/
theorem deconv_restores_exact_leading_coeff
    (c_true c_raw : Nat → Int) {p m r v_L : Nat} {m1 m1' : Int}
    (hp : BSD2.IsPrime p)
    (hcong : ((p ^ (m + 1) : Nat) : Int) ∣
      c_true r - (c_raw r + m1 * (natChoose (p ^ m) r : Int)))
    (hval : HasIntPadicVal p (c_true r) v_L) (hvL : v_L < m) :
    (1 ≤ r → r < p →
      ((p ^ m : Nat) : Int) ∣ (c_true r - c_raw r) ∧
      HasIntPadicVal p (c_raw r) v_L ∧
      ((p ^ (m - v_L) : Nat) : Int) ∣
        (c_true r / ((p ^ v_L : Nat) : Int) - c_raw r / ((p ^ v_L : Nat) : Int))) ∧
    (r = p → 1 ≤ m →
      ((p ^ (m - 1) : Nat) : Int) ∣ (c_true r - c_raw r) ∧
      ((p : Int) ∣ (m1 - m1') →
        ((p ^ m : Nat) : Int) ∣ (c_true r - (c_raw r + m1' * (natChoose (p ^ m) r : Int))) ∧
        HasIntPadicVal p (c_raw r + m1' * (natChoose (p ^ m) r : Int)) v_L ∧
        ((p ^ (m - v_L) : Nat) : Int) ∣
          (c_true r / ((p ^ v_L : Nat) : Int) -
            (c_raw r + m1' * (natChoose (p ^ m) r : Int)) / ((p ^ v_L : Nat) : Int)))) := by
  have hcong_m : ((p ^ m : Nat) : Int) ∣
      c_true r - (c_raw r + m1 * (natChoose (p ^ m) r : Int)) :=
    Int.dvd_trans (pow_dvd_pow_of_le_int p (by omega)) hcong
  constructor
  · intro hr1 hrp
    have hch : ((p ^ m : Nat) : Int) ∣ (natChoose (p ^ m) r : Int) :=
      Int.natCast_dvd_natCast.mpr (choose_prime_pow_dvd_of_lt hp hr1 hrp)
    have hdiff : ((p ^ m : Nat) : Int) ∣ c_true r - c_raw r := by
      have hrew : c_true r - c_raw r =
          (c_true r - (c_raw r + m1 * (natChoose (p ^ m) r : Int))) +
          m1 * (natChoose (p ^ m) r : Int) := by grind
      rw [hrew]
      exact Int.dvd_add hcong_m (Int.dvd_mul_of_dvd_right hch)
    have ⟨hvraw, hunit⟩ := hasIntPadicVal_of_dvd_sub hp hval hvL hdiff
    exact ⟨hdiff, hvraw, hunit⟩
  · intro hrp hm1
    subst r
    have hch_m1 : ((p ^ (m - 1) : Nat) : Int) ∣ (natChoose (p ^ m) p : Int) :=
      Int.natCast_dvd_natCast.mpr (choose_prime_pow_at_p_val hp hm1).1
    have hcong_m1 : ((p ^ (m - 1) : Nat) : Int) ∣
        c_true p - (c_raw p + m1 * (natChoose (p ^ m) p : Int)) :=
      Int.dvd_trans (pow_dvd_pow_of_le_int p (by omega)) hcong_m
    refine ⟨?_, ?_⟩
    · have hrew : c_true p - c_raw p =
          (c_true p - (c_raw p + m1 * (natChoose (p ^ m) p : Int))) +
          m1 * (natChoose (p ^ m) p : Int) := by grind
      rw [hrew]
      exact Int.dvd_add hcong_m1 (Int.dvd_mul_of_dvd_right hch_m1)
    · intro hm1_eq
      have hshift_dvd : ((p ^ m : Nat) : Int) ∣ (m1 - m1') * (natChoose (p ^ m) p : Int) := by
        obtain ⟨a, ha⟩ := hm1_eq
        obtain ⟨b, hb⟩ := hch_m1
        have hpm_split : ((p ^ m : Nat) : Int) = (p : Int) * ((p ^ (m - 1) : Nat) : Int) := by
          have hn : p ^ m = p * p ^ (m - 1) := by
            conv => lhs; rw [← Nat.sub_add_cancel hm1, Nat.pow_succ, Nat.mul_comm]
          rw [hn, Int.natCast_mul]
        refine ⟨a * b, ?_⟩
        rw [ha, hb, hpm_split]; grind
      have hdiff_m : ((p ^ m : Nat) : Int) ∣
          c_true p - (c_raw p + m1' * (natChoose (p ^ m) p : Int)) := by
        have hrew : c_true p - (c_raw p + m1' * (natChoose (p ^ m) p : Int)) =
            (c_true p - (c_raw p + m1 * (natChoose (p ^ m) p : Int))) +
            (m1 - m1') * (natChoose (p ^ m) p : Int) := by grind
        rw [hrew]
        exact Int.dvd_add hcong_m hshift_dvd
      have ⟨hv_corr, hunit⟩ := hasIntPadicVal_of_dvd_sub hp hval hvL hdiff_m
      exact ⟨hdiff_m, hv_corr, hunit⟩

/-- Sharpness at `r = p`: shifting `m1` by a non-multiple of `p` changes the deconvolved
    coefficient modulo `p^m`! -/
theorem deconv_at_p_ambiguous_without_m1 {p m : Nat} (c_raw_p m1 m1' : Int)
    (hp : BSD2.IsPrime p) (hm : 1 ≤ m) (hneq : ¬ ((p : Int) ∣ (m1' - m1))) :
    ¬ (((p ^ m : Nat) : Int) ∣
      ((c_raw_p + m1' * (natChoose (p ^ m) p : Int)) -
       (c_raw_p + m1 * (natChoose (p ^ m) p : Int)))) := by
  intro hdvd
  have hsub : (c_raw_p + m1' * (natChoose (p ^ m) p : Int)) -
      (c_raw_p + m1 * (natChoose (p ^ m) p : Int)) =
      (m1' - m1) * (natChoose (p ^ m) p : Int) := by grind
  rw [hsub, choose_prime_pow_at_p_eq hp hm] at hdvd
  have hpm_split : ((p ^ m : Nat) : Int) = ((p ^ (m - 1) : Nat) : Int) * (p : Int) := by
    have hn : p ^ m = p ^ (m - 1) * p := by
      conv => lhs; rw [← Nat.sub_add_cancel hm, Nat.pow_succ]
    rw [hn, Int.natCast_mul]
  obtain ⟨q, hq⟩ := hdvd
  have hpm1_ne : ((p ^ (m - 1) : Nat) : Int) ≠ 0 := by
    have := prime_pow_pos hp (m - 1); omega
  have hmul : ((p ^ (m - 1) : Nat) : Int) *
      ((m1' - m1) * (natChoose (p ^ m - 1) (p - 1) : Int)) =
      ((p ^ (m - 1) : Nat) : Int) * ((p : Int) * q) := by
    calc ((p ^ (m - 1) : Nat) : Int) *
          ((m1' - m1) * (natChoose (p ^ m - 1) (p - 1) : Int))
        = (m1' - m1) * ((p ^ (m - 1) * natChoose (p ^ m - 1) (p - 1) : Nat) : Int) := by
          rw [Int.natCast_mul]; grind
      _ = ((p ^ m : Nat) : Int) * q := hq
      _ = ((p ^ (m - 1) : Nat) : Int) * ((p : Int) * q) := by rw [hpm_split]; grind
  have hp_dvd_prod : (p : Int) ∣ (natChoose (p ^ m - 1) (p - 1) : Int) * (m1' - m1) :=
    ⟨q, by have := Int.eq_of_mul_eq_mul_left hpm1_ne hmul; grind⟩
  have hnd : ¬ (p ∣ natChoose (p ^ m - 1) (p - 1)) := by
    intro h
    have h0 := Nat.mod_eq_zero_of_dvd h
    have h1 := choose_prime_pow_pred_mod_prime hp hm
    omega
  exact hneq (int_dvd_of_prime_dvd_mul_nat hp hp_dvd_prod hnd)

/-! ## Part 5: Strong p-adic BSD Double-Zero vs `#Ш[p^∞] = p^2` Separation -/

/-- **Theorem (`strong_pbsd_double_zero_vs_sha_separation`):**
    Combining the BCS/Perrin-Riou/Schneider valuation identity
      `v_p(c_r) = v_p(Reg_p) - r + v_p(#Ш[p^∞])`
    with `symplectic_sha_valuation_even` (unconditional evenness of `symplecticShaValuation L`):
    1. `vSha` is always even (`vSha % 2 = 0`), ruling out any odd valuation excess.
    2. **Regular regulator (`vReg = r`) with `v_p(c_r) = vReg - r + 2`** forces
       `vSha = 2`, hence `#Ш[p^∞] = p^2` (and half-valuation `1`).
    3. **Double zero (`vReg = r + 2`) with `v_p(c_r) = 2`** forces
       `vSha = 0`, hence `#Ш[p^∞] = 1` (and half-valuation `0`).
    4. **Single zero (`vReg = r + 1`) with `v_p(c_r) = 1`** forces
       `vSha = 0`, hence `#Ш[p^∞] = 1`.
    Thus observing `v_p(c_r) = 2` alone cannot distinguish `#Ш[p^∞] = p^2` from a regulator
    double zero; the kernel-certified `PadicRegulatorCert` (`valTarget = vReg`) resolves it. -/
theorem strong_pbsd_double_zero_vs_sha_separation
    (p r vReg vCr : Nat) (L : List SymplecticShaPair)
    (h_bcs : vCr = vReg - r + symplecticShaValuation L) :
    (symplecticShaValuation L % 2 = 0 ∧
      ∀ k : Nat, vCr - (vReg - r) ≠ 2 * k + 1) ∧
    (vReg = r → vCr = vReg - r + 2 →
      symplecticShaValuation L = 2 ∧
      symplecticHalfValuation L = 1 ∧
      p ^ symplecticShaValuation L = p ^ 2) ∧
    (vReg = r + 2 → vCr = 2 →
      symplecticShaValuation L = 0 ∧
      symplecticHalfValuation L = 0 ∧
      p ^ symplecticShaValuation L = 1) ∧
    (vReg = r + 1 → vCr = 1 →
      symplecticShaValuation L = 0 ∧
      symplecticHalfValuation L = 0 ∧
      p ^ symplecticShaValuation L = 1) := by
  have heven : symplecticShaValuation L % 2 = 0 := symplectic_sha_valuation_even L
  have hhalf : symplecticShaValuation L = 2 * symplecticHalfValuation L :=
    symplectic_sha_valuation_eq_twice_half L
  refine ⟨⟨heven, fun k => by omega⟩, ?_, ?_, ?_⟩
  · intro hreg hcr
    have hsha : symplecticShaValuation L = 2 := by omega
    exact ⟨hsha, by omega, by rw [hsha]⟩
  · intro hreg hcr
    have hsha : symplecticShaValuation L = 0 := by omega
    exact ⟨hsha, by omega, by rw [hsha, Nat.pow_zero]⟩
  · intro hreg hcr
    have hsha : symplecticShaValuation L = 0 := by omega
    exact ⟨hsha, by omega, by rw [hsha, Nat.pow_zero]⟩

/-! ## Part 6: Concrete Instantiations (`709a1@7`, `24546a1@5`, `234446a1@7`, `19047851a1@5`) -/

theorem prime_5_deconv : BSD2.IsPrime 5 := BSD2.isPrime_of_dc_cert (B := 3) (fuel := 1) (by decide)
theorem prime_7_deconv : BSD2.IsPrime 7 := BSD2.isPrime_of_dc_cert (B := 3) (fuel := 1) (by decide)

/-- **`709a1@7` (Rank 2, `p = 7`, double zero `vReg = 4 = r + 2`, `v_7(c_2) = 2`):**
    Provenance: `padicReg_709a1_p7.valTarget = 4` (`PrimeConductorAtlasCAP.lean`) and
    `L_2 ≡ 98 = 2 · 7^2 (mod 343)` (`paper/math_comp_noncm_bsd.tex`).
    Since `r = 2 < 7 = p`, `ω_m(T)` leaves `c_2 (mod 7^m)` invariant at every level `m`,
    and double-zero separation forces `vSha = 0` (`#Ш[7^∞] = 1`). -/
theorem omega_sep_709a1_p7 (L : List SymplecticShaPair)
    (h_bcs : 2 = 4 - 2 + symplecticShaValuation L) :
    (∀ m : Nat, 7 ^ m ∣ natChoose (7 ^ m) 2) ∧
    HasIntPadicVal 7 98 2 ∧
    symplecticShaValuation L = 0 ∧
    7 ^ symplecticShaValuation L = 1 := by
  have hsep := (strong_pbsd_double_zero_vs_sha_separation 7 2 4 2 L h_bcs).2.2.1 rfl rfl
  refine ⟨fun m => choose_prime_pow_dvd_of_lt prime_7_deconv (by decide) (by decide),
    ⟨⟨2, by decide⟩, by decide⟩, hsep.1, hsep.2.2⟩

/-- **`24546a1@5` (Rank 3, `p = 5`, double zero `vReg = 5 = r + 2`, `v_5(c_3) = 2`):**
    Directly linked to kernel-verified `pRegV7_24546a1_p5` and `pbsdV7_24546a1_p5`.
    Since `r = 3 < 5 = p`, `ω_4(T)` leaves `c_3 (mod 5^4)` invariant, and `vReg = 5`
    separates the double zero from `#Ш[5^∞] = 5^2`, forcing `vSha = 0` (`#Ш[5^∞] = 1`). -/
theorem omega_sep_24546a1_p5 (L : List SymplecticShaPair)
    (h_bcs : 2 = pRegV7_24546a1_p5.valTarget - pbsdV7_24546a1_p5.r + symplecticShaValuation L) :
    pRegV7_24546a1_p5.isValid = true ∧
    pbsdV7_24546a1_p5.isValid = true ∧
    5 ^ 4 ∣ natChoose (5 ^ 4) 3 ∧
    HasIntPadicVal 5 (pbsdV7_24546a1_p5.cCorrMod : Int) 2 ∧
    symplecticShaValuation L = 0 ∧
    5 ^ symplecticShaValuation L = 1 := by
  have hsep := (strong_pbsd_double_zero_vs_sha_separation 5 pbsdV7_24546a1_p5.r
    pRegV7_24546a1_p5.valTarget 2 L h_bcs).2.2.1 rfl rfl
  refine ⟨pRegV7_24546a1_p5_valid, double_zero_rank3_24546a1_p5_certified.2.2,
    choose_prime_pow_dvd_of_lt prime_5_deconv (by decide) (by decide),
    ⟨⟨22, by decide⟩, by decide⟩, hsep.1, hsep.2.2⟩

/-- **`234446a1@7` (Rank 4, `p = 7`, single zero `vReg = 5 = r + 1`, `v_7(c_4) = 1`):**
    Directly linked to kernel-verified `pRegV7_234446a1_p7` and `pbsdV7_234446a1_p7`.
    Since `r = 4 < 7 = p`, `ω_3(T)` leaves `c_4 (mod 7^3)` invariant, and single-zero
    separation forces `vSha = 0` (`#Ш[7^∞] = 1`). -/
theorem omega_sep_234446a1_p7 (L : List SymplecticShaPair)
    (h_bcs : 1 = pRegV7_234446a1_p7.valTarget - pbsdV7_234446a1_p7.r + symplecticShaValuation L) :
    pRegV7_234446a1_p7.isValid = true ∧
    pbsdV7_234446a1_p7.isValid = true ∧
    7 ^ 3 ∣ natChoose (7 ^ 3) 4 ∧
    HasIntPadicVal 7 (pbsdV7_234446a1_p7.cCorrMod : Int) 1 ∧
    symplecticShaValuation L = 0 ∧
    7 ^ symplecticShaValuation L = 1 := by
  have hsep := (strong_pbsd_double_zero_vs_sha_separation 7 pbsdV7_234446a1_p7.r
    pRegV7_234446a1_p7.valTarget 1 L h_bcs).2.2.2 rfl rfl
  refine ⟨pRegV7_234446a1_p7_valid, minimal_rank4_234446a1_strong_pbsd_certified.2.2.2.2,
    choose_prime_pow_dvd_of_lt prime_7_deconv (by decide) (by decide),
    ⟨⟨3, by decide⟩, by decide⟩, hsep.1, hsep.2.2⟩

/-- **`19047851a1@5` (Rank 5, critical case `r = p = 5`, `m = 3`, `vReg = 6`, `v_5(c_5) = 1`):**
    Directly linked to kernel-verified `pRegV7_19047851a1_p5` and `pbsdV7_19047851a1_p5`.
    Here `r = p = 5`, so `choose_prime_pow_at_p_val` gives `5^2 ∣ natChoose 125 5` and
    `¬ (5^3 ∣ natChoose 125 5)`, with exact residue `v7BinomNat 125 5 % 125 = 25`.
    The shift `omegaShiftM1 = 2` maps `-(560 : Int) % 125 = 65` to `115 = cCorrMod`
    modulo `125` (non-trivial mod `5^3`, invariant mod `5^2`), and forces `vSha = 0`. -/
theorem omega_sep_19047851a1_p5 (L : List SymplecticShaPair)
    (h_bcs : 1 = pRegV7_19047851a1_p5.valTarget - pbsdV7_19047851a1_p5.r + symplecticShaValuation L) :
    pRegV7_19047851a1_p5.isValid = true ∧
    pbsdV7_19047851a1_p5.isValid = true ∧
    (5 ^ 2 ∣ natChoose (5 ^ 3) 5 ∧ ¬ (5 ^ 3 ∣ natChoose (5 ^ 3) 5)) ∧
    v7BinomNat (5 ^ 3) 5 % (5 ^ 3) = 25 ∧
    ((5 ^ 3 : Nat) : Int) ∣
      ((pbsdV7_19047851a1_p5.cCorrMod : Int) -
        (-(pbsdV7_19047851a1_p5.cRaw : Int) +
          pbsdV7_19047851a1_p5.omegaShiftM1 * (v7BinomNat (5 ^ 3) 5 : Int))) ∧
    (-(pbsdV7_19047851a1_p5.cRaw : Int)) % 125 ≠ (pbsdV7_19047851a1_p5.cCorrMod : Int) % 125 ∧
    HasIntPadicVal 5 (pbsdV7_19047851a1_p5.cCorrMod : Int) 1 ∧
    symplecticShaValuation L = 0 ∧
    5 ^ symplecticShaValuation L = 1 := by
  have hval := choose_prime_pow_at_p_val (p := 5) (m := 3) prime_5_deconv (by decide)
  have hmod := choose_prime_pow_at_p_mod_prime_pow (p := 5) (m := 3) prime_5_deconv (by decide)
  have hbridge : v7BinomNat (5 ^ 3) 5 = natChoose (5 ^ 3) 5 := v7BinomNat_eq_natChoose (5 ^ 3) 5
  have hsep := (strong_pbsd_double_zero_vs_sha_separation 5 pbsdV7_19047851a1_p5.r
    pRegV7_19047851a1_p5.valTarget 1 L h_bcs).2.2.2 rfl rfl
  have hdeconv : ((5 ^ 3 : Nat) : Int) ∣
      ((pbsdV7_19047851a1_p5.cCorrMod : Int) -
        (-(pbsdV7_19047851a1_p5.cRaw : Int) +
          pbsdV7_19047851a1_p5.omegaShiftM1 * (v7BinomNat (5 ^ 3) 5 : Int))) := by
    rw [hbridge]
    have hq : natChoose (5 ^ 3) 5 = (5 ^ 3) * (natChoose (5 ^ 3) 5 / (5 ^ 3)) + 5 ^ 2 := by
      have hdm := Nat.div_add_mod (natChoose (5 ^ 3) 5) (5 ^ 3)
      rw [hmod] at hdm
      exact hdm.symm
    refine ⟨5 - 2 * ((natChoose (5 ^ 3) 5 / (5 ^ 3) : Nat) : Int), ?_⟩
    rw [hq, Int.natCast_add, Int.natCast_mul]
    have h125 : ((5 ^ 3 : Nat) : Int) = 125 := by decide
    have h25 : ((5 ^ 2 : Nat) : Int) = 25 := by decide
    have hcr : pbsdV7_19047851a1_p5.cCorrMod = 115 := rfl
    have hcraw : pbsdV7_19047851a1_p5.cRaw = 560 := rfl
    have hom : pbsdV7_19047851a1_p5.omegaShiftM1 = 2 := rfl
    rw [h125, h25, hcr, hcraw, hom]
    grind
  refine ⟨pRegV7_19047851a1_p5_valid, minimal_rank5_19047851a1_strong_pbsd_certified.2.2.2.2.2.2,
    hval, by rw [hbridge]; exact hmod, hdeconv, by decide,
    ⟨⟨23, by decide⟩, by decide⟩, hsep.1, hsep.2.2⟩

end BSDRank2
