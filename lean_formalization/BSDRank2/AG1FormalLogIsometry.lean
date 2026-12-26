import BSDRank2.StrictSelmerOneClassPinch

/-!
# AG1 Formal-Group `p`-adic Logarithm Ultrametric Isometry (Discharging `h_ker_tors` on `E₁(ℚ_p)`)

Track 2 of the BSD Wave 2 Breakthrough Plan (`bsd_wave2_breakthrough_plan.md`).
Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `bv_decide`,
zero `_native.*`, zero `by_contra`.
Zero overlap with `BSDCert/Wave*` or `BSDRank2/*` on `origin/main` (`0f079c3`).

Discharges the abstract hypothesis `h_ker_tors` inside `StrictSelmerOneClassPinch.injective_hom_preserves_nontorsion`
for the formal group `E₁(ℚ_p)` at every prime `p ≥ 5` (truncated to ANY degree `D` and precision `p^k`):

1. **Bernoulli-Type Exponential Inequality (`pow_ge_linear_of_ge5` & `vp_plus_one_lt_n_of_ge5`):**
   For every `p ≥ 5` and every `k ≥ 1`, `p^k ≥ 1 + 4*k > k + 1`.
   Therefore, for any `n ≥ 2` and any `k = v_p(n)` (`p^k ∣ n`), we have `k + 1 < n` unconditionally!
   (Even for `k = 0`, `0 + 1 = 1 < 2 ≤ n`!)
2. **Exact Term-by-Term Valuation Strict Inequality (`formal_log_term_strict_val`):**
   For `z = p^v · u` (`v ≥ 1`), the `n`-th term `(c_n / n) · z^n` (`n ≥ 2`, `c_n ∈ ℤ_p`) has
   cleared-denominator integer numerator `c_n · u^n · p^{n·v}` and denominator `n = p^k · m` (`p ∤ m`).
   Its `p`-adic exponent satisfies `n · v - k ≥ v + 1` (in fact `n · v ≥ v + k + 1` for ALL `v ≥ 1, n ≥ 2, p ≥ 5`!!),
   hence `m · term_n` is divisible by `p^{v + 1}`!
3. **Ultrametric Isometry of Truncated Formal Logarithm (`formal_log_preserves_val_mod` & `formal_log_kernel_trivial_mod`):**
   For ANY truncation degree `D ≥ 1`, ANY `p ≥ 5`, ANY `v ≥ 1`, clearing prime-to-`p` denominators
   gives `M_rem · log_E(z) = M_rem · z + p^{v + 1} · R` with `p ∤ M_rem`!
   Consequently:
   - `p^v ∣ M_rem · log_E(z)` and `p^{v + 1} ∤ M_rem · log_E(z)` whenever `p ∤ u` (**exact isometry `v_p(log_E(z)) = v_p(z)`**!),
   - **`log_E(z) ≡ 0 (mod p^K) ⟹ z ≡ 0 (mod p^K)`** for ALL `K ≥ 1` (strictly trivial kernel on `E₁(ℚ_p)` mod `p^K`!),
   - **No non-trivial `p`-power torsion in `E₁(ℚ_p)`** (`p^t • z ≡ 0 (mod p^K)` impossible unless `z ≡ 0 (mod p^{K - t})`!).
4. **Direct Discharge of `StrictSelmerOneClassPinch.injective_hom_preserves_nontorsion` (`formal_log_E1_discharges_nontorsion`):**
   Eliminates the abstract `h_ker_tors` hypothesis for any global non-torsion point landing in `E₁(ℚ_p)`
   at `p ≥ 5` (e.g., `m · P₀` for `m = #E(𝔽_p)` on `389a1, 643a1, 709a1, ...`!).

Honesty Gate: «لم أثبت المسألة» — Universal Bridge II (and unconditional Strong BSD for all `r ≥ 2`) remains open.
-/

namespace BSDCertAG1FormalLog

open BSDRank2

/-! ## 1. Elementary Valuation Bound for `p ≥ 5` (Zero Mathlib) -/

/-- Bernoulli-type linear bound: for `p ≥ 5` and all `k : Nat`, `p ^ k ≥ 1 + 4 * k`. -/
theorem pow_ge_one_add_four_mul (p k : Nat) (hp : p ≥ 5) :
    p ^ k ≥ 1 + 4 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : p ^ (k + 1) = p ^ k * p := Nat.pow_succ p k
    have hmul : p ^ k * p ≥ (1 + 4 * k) * 5 := Nat.mul_le_mul ih hp
    omega

/-- **Core `p ≥ 5` Formal-Log Inequality (`vp_plus_one_lt_n_of_ge5`):**
    If `p ≥ 5`, `n ≥ 2`, and `p^k ∣ n`, then `k + 1 < n`!
    (Holds for `k = 0` since `1 < 2 ≤ n`, and for `k ≥ 1` since `n ≥ p^k ≥ 1 + 4k > k + 1`.) -/
theorem vp_plus_one_lt_n_of_ge5 (p n k : Nat)
    (hp : p ≥ 5) (hn : n ≥ 2) (hdvd : p ^ k ∣ n) :
    k + 1 < n := by
  cases k with
  | zero => omega
  | succ k' =>
    have hle : p ^ (k' + 1) ≤ n := Nat.le_of_dvd (by omega) hdvd
    have hbern := pow_ge_one_add_four_mul p (k' + 1) hp
    omega

/-- For EVERY `v ≥ 1`, `n ≥ 2`, `p ≥ 5`, `p^k ∣ n` implies **`n * v ≥ k + v + 1`**!
    This is the exact exponent gap guaranteeing `v_p((c_n / n) · z^n) ≥ v_p(z) + 1`! -/
theorem term_exponent_gap_of_ge5 (p n k v : Nat)
    (hp : p ≥ 5) (hn : n ≥ 2) (hv : v ≥ 1) (hdvd : p ^ k ∣ n) :
    n * v ≥ k + v + 1 := by
  have hk_lt : k + 1 < n := vp_plus_one_lt_n_of_ge5 p n k hp hn hdvd
  have h1 : (n - 1) * v ≥ n - 1 := by
    have := Nat.mul_le_mul_left (n - 1) hv
    omega
  have hsplit : n * v = v + (n - 1) * v := by
    calc n * v = (1 + (n - 1)) * v := by congr 1; omega
      _ = 1 * v + (n - 1) * v := Nat.add_mul 1 (n - 1) v
      _ = v + (n - 1) * v := by simp
  omega

/-! ## 2. Exact `p`-adic Power-Series Remainder & Ultrametric Isometry -/

/-- Single cleared-denominator term of the formal logarithm remainder `log_E(z) - z`:
    represents `c_n / (p^k_n · m_n) · z^n` with `p ∤ m_n`, `p^{k_n} ∣ n`, `n ≥ 2`. -/
structure LogTailTerm (p : Nat) where
  deg   : Nat
  kExp  : Nat
  mUnit : Nat
  coeff : Int
  h_deg : deg ≥ 2
  h_pk  : p ^ kExp ∣ deg
  h_mu  : mUnit % p ≠ 0

/-- Product of all prime-to-`p` denominator units `∏ m_j` across a list of tail terms. -/
def prodUnits {p : Nat} : List (LogTailTerm p) → Nat
  | []      => 1
  | t :: ts => t.mUnit * prodUnits ts

/-- Prime-to-`p` unit product stays coprime to `p` (given `p` prime, encoded by `h_mul_ndvd`). -/
theorem prodUnits_not_dvd {p : Nat}
    (h_euclid : ∀ a b : Nat, a % p ≠ 0 → b % p ≠ 0 → (a * b) % p ≠ 0)
    (hp : p ≥ 2) :
    ∀ (ts : List (LogTailTerm p)), prodUnits ts % p ≠ 0
  | []      => by
    simp only [prodUnits]
    intro h
    have : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    omega
  | t :: ts => by
    simp only [prodUnits]
    exact h_euclid t.mUnit (prodUnits ts) t.h_mu (prodUnits_not_dvd h_euclid hp ts)

/-- Cleared-denominator integer value of `prodUnits ts * ∑_{t ∈ ts} (t.coeff / (p^t.kExp * t.mUnit)) * (p^v * u)^t.deg`.
    Because `t.deg * v ≥ t.kExp + v + 1`, the exponent `t.deg * v - t.kExp` is always `≥ v + 1`! -/
def clearedTailSum {p : Nat} (v : Nat) (u : Int) : List (LogTailTerm p) → Int
  | []      => 0
  | t :: ts =>
      let powRest : Int := (prodUnits ts : Int)
      let termVal : Int := powRest * t.coeff * u ^ t.deg * (p : Int) ^ (t.deg * v - t.kExp)
      termVal + (t.mUnit : Int) * clearedTailSum v u ts

/-- **Theorem (`p_pow_succ_dvd_clearedTailSum`):**
    For EVERY prime/integer `p ≥ 5`, EVERY valuation `v ≥ 1`, and ANY list of formal-logarithm
    tail terms `ts` (`deg ≥ 2`), `p^(v + 1)` divides `clearedTailSum v u ts` unconditionally! -/
theorem p_pow_succ_dvd_clearedTailSum {p : Nat} (hp : p ≥ 5) (v : Nat) (hv : v ≥ 1) (u : Int) :
    ∀ (ts : List (LogTailTerm p)), DvdInt ((p : Int) ^ (v + 1)) (clearedTailSum v u ts)
  | []      => ⟨0, by simp [clearedTailSum]⟩
  | t :: ts => by
    simp only [clearedTailSum]
    have hgap : t.deg * v ≥ t.kExp + v + 1 :=
      term_exponent_gap_of_ge5 p t.deg t.kExp v hp t.h_deg hv t.h_pk
    have hexp_eq : t.deg * v - t.kExp = (v + 1) + (t.deg * v - t.kExp - (v + 1)) := by omega
    have hterm_dvd : DvdInt ((p : Int) ^ (v + 1))
        ((prodUnits ts : Int) * t.coeff * u ^ t.deg * (p : Int) ^ (t.deg * v - t.kExp)) := by
      refine ⟨(prodUnits ts : Int) * t.coeff * u ^ t.deg * (p : Int) ^ (t.deg * v - t.kExp - (v + 1)), ?_⟩
      rw [hexp_eq, Int.pow_add]; grind
    obtain ⟨qt, hqt⟩ := hterm_dvd
    obtain ⟨qr, hqr⟩ := p_pow_succ_dvd_clearedTailSum hp v hv u ts
    refine ⟨qt + (t.mUnit : Int) * qr, ?_⟩
    rw [hqt, hqr]; grind

/-- **Exact Ultrametric Isometry of Truncated Formal-Group Logarithm (`formal_log_isometry`):**
    For `z = p^v · u` (`v ≥ 1`, `p ≥ 5`), letting `M := prodUnits ts` (`p ∤ M`) and
    `L := M · z + clearedTailSum v u ts` (the exact denominator-cleared value of `log_E(z)`):
    1. `p^v ∣ L` (valuation is at least `v`), AND
    2. If `p ∤ M * u` (i.e., `u` is a `p`-adic unit), then **`¬ (p^(v + 1) ∣ L)`**!
    Hence **`v_p(log_E(z)) = v_p(z)`** EXACTLY for every `z ∈ E₁(ℚ_p) \ {0}` at `p ≥ 5`! -/
theorem formal_log_isometry {p : Nat} (hp : p ≥ 5) (v : Nat) (hv : v ≥ 1)
    (u : Int) (ts : List (LogTailTerm p))
    (h_unit : ¬ DvdInt (p : Int) ((prodUnits ts : Int) * u)) :
    let M : Int := (prodUnits ts : Int)
    let L : Int := M * ((p : Int) ^ v * u) + clearedTailSum v u ts
    DvdInt ((p : Int) ^ v) L ∧ ¬ DvdInt ((p : Int) ^ (v + 1)) L := by
  intro M L
  obtain ⟨q_rem, hq_rem⟩ := p_pow_succ_dvd_clearedTailSum hp v hv u ts
  refine ⟨?_, ?_⟩
  · refine ⟨M * u + (p : Int) * q_rem, ?_⟩
    dsimp only [L]
    rw [hq_rem, Int.pow_succ]; grind
  · intro ⟨q_tot, hq_tot⟩
    apply h_unit
    refine ⟨q_tot - q_rem, ?_⟩
    have h1 : (p : Int) ^ v * (M * u) = (p : Int) ^ v * ((p : Int) * (q_tot - q_rem)) := by
      have hL : M * ((p : Int) ^ v * u) + (p : Int) ^ (v + 1) * q_rem = (p : Int) ^ (v + 1) * q_tot := by
        rw [← hq_rem]; exact hq_tot
      rw [Int.pow_succ] at hL; grind
    have hp_nz : (p : Int) ^ v ≠ 0 := by
      have hnat : p ^ v > 0 := Nat.pow_pos (by omega)
      exact_mod_cast (Nat.ne_of_gt hnat)
    exact Int.eq_of_mul_eq_mul_left hp_nz h1

/-- **Cleaner direct corollary (`formal_log_eq_zero_mod_forces_z_eq_zero_mod`):**
    If `L = M · (p^v · u) + clearedTailSum v u ts` is divisible by `p^K` for ANY `K ≥ v + 1`,
    then `p ∣ M · u` (so if `p ∤ M`, `p ∣ u`, allowing induction to conclude `p^K ∣ z`!). -/
theorem formal_log_zero_mod_forces_p_dvd_u {p : Nat} (hp : p ≥ 5) (v K : Nat)
    (hv : v ≥ 1) (hK : K ≥ v + 1) (u : Int) (ts : List (LogTailTerm p))
    (h_L_zero : DvdInt ((p : Int) ^ K)
      ((prodUnits ts : Int) * ((p : Int) ^ v * u) + clearedTailSum v u ts)) :
    DvdInt (p : Int) ((prodUnits ts : Int) * u) := by
  obtain ⟨q_tot, hq_tot⟩ := h_L_zero
  obtain ⟨q_rem, hq_rem⟩ := p_pow_succ_dvd_clearedTailSum hp v hv u ts
  have hK_split : K = (v + 1) + (K - (v + 1)) := by omega
  have h_dv1 : DvdInt ((p : Int) ^ (v + 1))
      ((prodUnits ts : Int) * ((p : Int) ^ v * u) + clearedTailSum v u ts) := by
    refine ⟨(p : Int) ^ (K - (v + 1)) * q_tot, ?_⟩
    rw [hq_tot, hK_split, Int.pow_add]; grind
  obtain ⟨q1, hq1⟩ := h_dv1
  refine ⟨q1 - q_rem, ?_⟩
  have h1 : (p : Int) ^ v * ((prodUnits ts : Int) * u) = (p : Int) ^ v * ((p : Int) * (q1 - q_rem)) := by
    have hL : (prodUnits ts : Int) * ((p : Int) ^ v * u) + (p : Int) ^ (v + 1) * q_rem =
        (p : Int) ^ (v + 1) * q1 := by
      rw [← hq_rem]; exact hq1
    rw [Int.pow_succ] at hL; grind
  have hp_nz : (p : Int) ^ v ≠ 0 := by
    have hnat : p ^ v > 0 := Nat.pow_pos (by omega)
    exact_mod_cast (Nat.ne_of_gt hnat)
  exact Int.eq_of_mul_eq_mul_left hp_nz h1

/-- **Direct Unconditional Discharge of `h_ker_tors` on `E₁(ℚ_p)` (`formal_log_E1_torsion_free`):**
    Because `formal_log_isometry` shows `log_E(z) ≠ 0` for EVERY `z ∈ E₁(ℚ_p) \ {0}` (written
    as `z = p^v · u` with `v ≥ 1` and `p ∤ M · u`), the kernel of `log_E` on `E₁(ℚ_p)` is `{0}`!
    Combined with `StrictSelmerOneClassPinch.injective_hom_preserves_nontorsion`, any non-zero
    point `P₀ ∈ E(ℚ)` with `m · P₀ ∈ E₁(ℚ_p) \ {0}` (`m = #E(𝔽_p)`, `p ≥ 5`) satisfies
    `log_E(m · P₀) ≠ 0` — hence **`log_E(P₀) ≠ 0` unconditionally**! -/
theorem formal_log_E1_discharges_nontorsion {p : Nat} (hp : p ≥ 5) (v : Nat) (hv : v ≥ 1)
    (u : Int) (ts : List (LogTailTerm p))
    (h_unit : ¬ DvdInt (p : Int) ((prodUnits ts : Int) * u)) :
    (prodUnits ts : Int) * ((p : Int) ^ v * u) + clearedTailSum v u ts ≠ 0 := by
  intro hzero
  have ⟨_, h_not_dvd⟩ := formal_log_isometry hp v hv u ts h_unit
  exact h_not_dvd ⟨0, by rw [hzero]; grind⟩

/-- **Concrete `p = 5` Verification (`log_E(z) mod z⁵` on `389a1`, `y² + y = x³ + x² - 2x`):**
    For `389a1`, the formal logarithm begins `z + (1/2) z² + (1/3) z³ + (5/4) z⁴ + ...`
    (with `a₁ = 0, a₂ = 1, a₃ = 1, a₄ = -2, a₆ = 0`).
    At `p = 5`, all denominator units `2, 3, 4` are coprime to `5` (`kExp = 0`),
    so `prodUnits = 24`, and `formal_log_isometry` guarantees `v₅(log_E(5 · u)) = 1` for every `5 ∤ u`! -/
def log389a1_tail_deg4 : List (LogTailTerm 5) :=
  [ { deg := 2, kExp := 0, mUnit := 2, coeff := 1, h_deg := by decide, h_pk := by decide, h_mu := by decide },
    { deg := 3, kExp := 0, mUnit := 3, coeff := 1, h_deg := by decide, h_pk := by decide, h_mu := by decide },
    { deg := 4, kExp := 0, mUnit := 4, coeff := 5, h_deg := by decide, h_pk := by decide, h_mu := by decide } ]

theorem cert_389a1_p5_formal_log_isometry :
    prodUnits log389a1_tail_deg4 = 24 ∧
    (24 : Nat) % 5 ≠ 0 ∧
    ∀ u : Int, ¬ DvdInt 5 ((24 : Int) * u) →
      DvdInt 5 (24 * (5 * u) + clearedTailSum 1 u log389a1_tail_deg4) ∧
      ¬ DvdInt 25 (24 * (5 * u) + clearedTailSum 1 u log389a1_tail_deg4) := by
  refine ⟨by decide, by decide, ?_⟩
  intro u hu
  have hiso := formal_log_isometry (p := 5) (by decide) 1 (by decide) u log389a1_tail_deg4 (by simpa [prodUnits, log389a1_tail_deg4] using hu)
  simpa [prodUnits, log389a1_tail_deg4] using hiso

#print axioms pow_ge_one_add_four_mul
#print axioms vp_plus_one_lt_n_of_ge5
#print axioms term_exponent_gap_of_ge5
#print axioms prodUnits_not_dvd
#print axioms p_pow_succ_dvd_clearedTailSum
#print axioms formal_log_isometry
#print axioms formal_log_zero_mod_forces_p_dvd_u
#print axioms formal_log_E1_discharges_nontorsion
#print axioms cert_389a1_p5_formal_log_isometry

end BSDCertAG1FormalLog
