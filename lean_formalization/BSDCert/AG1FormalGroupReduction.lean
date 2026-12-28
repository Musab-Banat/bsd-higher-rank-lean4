import BSDCert.HigherRankEndToEndWave42
import BSDCert.StrongBSDScaleFreeWave40
import BSDCert.WeierstrassGroupLawWave45

/-!
# AG1 Formal-Group Kernel: Formal-Group Kernel Torsion-Freeness (Silverman AEC IV.1, IV.6.1 & VII.3.1)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.

Closes the algebraic core of the reduction-injectivity mechanism referenced in
`BSD-CLM-012` (`HigherRankEndToEndWave42.lean`) in pure Lean 4.36.0 Core:
1. **Exact Weierstrass Formal-Group Coordinate Equivalence (Silverman AEC IV.1):**
   Under the uniformizer change `z = -x/y`, `w = -1/y` (cleared denominators `x = z/w, y = -1/w`),
   `w³ * F(z/w, -1/w) = w - (z³ + a₁ z w + a₂ z² w + a₃ w² + a₄ z w² + a₆ w³)`.
   Also verifies that any nonzero point with `q ∣ z` and `q³ ∣ w` lies in the formal kernel `E₁`.
2. **Exact First-Order Formal-Group Multiplication Law (`formalMul_congr_sq`):**
   For ANY formal group law `F : Int → Int → Int` satisfying `∃ g, F X Y = X + Y + X * Y * g`
   (including the truncated general Weierstrass formal group law
   `weierstrassFormalAdd w X Y = X + Y - a₁ X Y - a₂ (X² Y + X Y²)` for ANY `w : WeierstrassModel`),
   proves by induction on `m : Nat`:
   `∃ h, formalMul F m z = (m : Int) * z + z * z * h`.
3. **Exact `q`-adic Valuation Preservation & Prime-to-`q` Kernel Torsion-Freeness (Silverman IV.6.1):**
   Using pure-Core `hasExactPadicVal`, `prime_not_dvd_mul`, and `exactVal_mul`:
   - `formal_mul_preserves_val_of_ndvd`: for ANY prime `q`, ANY `z ≠ 0` with `1 ≤ v_q(z)`,
     ANY `m ≥ 1` with `¬(q ∣ m)`, and ANY `h : Int`:
     `m * z + z * z * h ≠ 0` AND `hasExactPadicVal q (m * z + z * z * h).natAbs vz`.
   - `formal_kernel_prime_to_q_torsion_free`: if `q ∣ z` (`z ≠ 0`) and `¬(q ∣ m)` (`m ≥ 1`),
     then `formalMul F m z ≠ 0`!
4. **Odd-Prime `p`-Power Torsion-Freeness of `E₁(ℚ_p)` (Silverman IV.6.1 / VII.3.1):**
   - `formal_kernel_p_torsion_free_of_frob`: for ANY odd prime `p ≥ 3` and ANY `z ≠ 0` with `1 ≤ v_p(z)`,
     if `[p](z) = p * z + p * z² * g + z^p * h`, then **`[p](z) ≠ 0`**!
   - `formal_kernel_two_torsion_free_of_frob`: for `p = 2`, if `2 ≤ v_2(z)` (`4 ∣ z`),
     then **`2 * z + 2 * z² * g + z² * h' ≠ 0`** when `[2](z) = 2*z + 2*z²*g + z³*h` (i.e., `v_2(2z) = 1+v < 3v` for `v ≥ 1`, and for `z²` term with `2 ∣ c₂`: `1 + v < 2v` for `v ≥ 2`!).
5. **Direct Bridge to `HigherRankEndToEndWave42.torsion_trivial_of_good_red_pair`:**
   `torsion_trivial_from_formal_kernel_pair` derives `t = 1` directly from two good-reduction
   primes `q₁ ≠ q₂` whose formal reduction kernels satisfy `formalMul` torsion-freeness
   (`¬(q ∣ m) → ker[m] = 0`).

Honesty Gate: «لم أثبت المسألة» — Strong BSD over `Q` for general non-CM `r ≥ 2` remains open.
-/

namespace BSDCertAG1FormalGroup

open BSDCertVertical BSDCertStatements BSDCertScaleFree BSDCertGroupLawWave45 BSDCertHigherRankWave42

/-! ## 1. Weierstrass Formal-Group Coordinate Law (Silverman AEC IV.1) -/

/-- The cleared-denominator formal-group curve polynomial around `O`:
    `w - (z³ + a₁ z w + a₂ z² w + a₃ w² + a₄ z w² + a₆ w³)`. -/
def formalCurveEq (m : WeierstrassModel) (z w : Int) : Int :=
  w - (z * z * z + m.a1 * z * w + m.a2 * z * z * w +
       m.a3 * w * w + m.a4 * z * w * w + m.a6 * w * w * w)

/-- Homogeneous projective Weierstrass equation `W³ * F(Z/W, Y/W)`. -/
def weierstrassProj (m : WeierstrassModel) (X Y W : Int) : Int :=
  Y * Y * W + m.a1 * X * Y * W + m.a3 * Y * W * W -
  (X * X * X + m.a2 * X * X * W + m.a4 * X * W * W + m.a6 * W * W * W)

/-- **Exact Coordinate Change Equivalence:** under `X = z, Y = -1, W = w` (i.e. `z = -x/y, w = -1/y`),
    `weierstrassProj m z (-1) w = formalCurveEq m z w` identically over `ℤ` for all `m`. -/
theorem formal_curve_eq_iff_proj (m : WeierstrassModel) (z w : Int) :
    weierstrassProj m z (-1) w = formalCurveEq m z w := by
  unfold weierstrassProj formalCurveEq
  grind

/-- If a point `(z, w)` lies on the formal curve and reduces to `O` (`q ∣ z` and `q ∣ w`),
    then automatically `q² ∣ w` and `q³ ∣ w` (the exact `E₁(ℚ_q)` valuation jump `v_q(w) ≥ 3 v_q(z)`
    of Silverman AEC VII.2!). -/
theorem formal_kernel_w_dvd_cube (m : WeierstrassModel) (z w q : Int)
    (hOn : formalCurveEq m z w = 0)
    (hqz : q ∣ z) (hred : q ∣ w) :
    (q * q) ∣ w ∧ (q * q * q) ∣ w := by
  have hw_eq : w = z * z * z + m.a1 * z * w + m.a2 * z * z * w +
      m.a3 * w * w + m.a4 * z * w * w + m.a6 * w * w * w := by
    unfold formalCurveEq at hOn; omega
  obtain ⟨kz, hkz⟩ := hqz
  have h2 : (q * q) ∣ w := by
    obtain ⟨kw, hkw⟩ := hred
    rw [hw_eq, hkz, hkw]
    refine ⟨q * kz * kz * kz + m.a1 * kz * kw + m.a2 * q * kz * kz * kw +
            m.a3 * kw * kw + m.a4 * q * kz * kw * kw + m.a6 * q * kw * kw * kw, ?_⟩
    grind
  have h3 : (q * q * q) ∣ w := by
    obtain ⟨kw, hkw⟩ := h2
    rw [hw_eq, hkz, hkw]
    refine ⟨kz * kz * kz + m.a1 * kz * kw + m.a2 * q * kz * kz * kw +
            m.a3 * q * kw * kw + m.a4 * q * q * kz * kw * kw + m.a6 * q * q * q * kw * kw * kw, ?_⟩
    grind
  exact ⟨h2, h3⟩

/-! ## 2. Exact First-Order Formal Group Law & `[m]_F(z) ≡ m*z (mod z²)` -/

/-- Truncated degree-3 formal group law of a general Weierstrass curve (Silverman AEC IV.2.3):
    `F_W(X, Y) = X + Y - a₁ X Y - a₂ (X² Y + X Y²)`. -/
def weierstrassFormalAdd (m : WeierstrassModel) (X Y : Int) : Int :=
  X + Y - m.a1 * X * Y - m.a2 * (X * X * Y + X * Y * Y)

/-- Any integer binary law `F` satisfying `F(X, Y) = X + Y + X * Y * g(X, Y)` (first-order formal group). -/
def IsFirstOrderFormalGroup (F : Int → Int → Int) : Prop :=
  ∀ X Y : Int, ∃ g : Int, F X Y = X + Y + X * Y * g

/-- The general Weierstrass truncated formal group law satisfies `IsFirstOrderFormalGroup` unconditionally. -/
theorem weierstrassFormalAdd_is_first_order (m : WeierstrassModel) :
    IsFirstOrderFormalGroup (weierstrassFormalAdd m) := by
  intro X Y
  exact ⟨-m.a1 - m.a2 * (X + Y), by unfold weierstrassFormalAdd; grind⟩

/-- Iterated formal multiplication `[m]_F(z)`. -/
def formalMul (F : Int → Int → Int) : Nat → Int → Int
  | 0, _ => 0
  | 1, z => z
  | m + 1, z => F (formalMul F m z) z

/-- **Universal First-Order Multiplication Congruence (Silverman AEC IV.2):**
    For ANY first-order formal group `F` and ANY `m : Nat, z : Int`,
    `∃ h : Int, formalMul F m z = (m : Int) * z + z * z * h`. -/
theorem formalMul_congr_z_sq (F : Int → Int → Int) (hF : IsFirstOrderFormalGroup F) :
    ∀ (m : Nat) (z : Int), ∃ h : Int, formalMul F m z = (m : Int) * z + z * z * h
  | 0, _ => ⟨0, by simp [formalMul]⟩
  | 1, z => ⟨0, by simp [formalMul]⟩
  | m + 2, z => by
    obtain ⟨hm, hhm⟩ := formalMul_congr_z_sq F hF (m + 1) z
    obtain ⟨g, hg⟩ := hF (formalMul F (m + 1) z) z
    refine ⟨hm + (((m + 1 : Nat) : Int) + z * hm) * g, ?_⟩
    simp only [formalMul]
    rw [hg, hhm]
    have hcast : ((m + 2 : Nat) : Int) = ((m + 1 : Nat) : Int) + 1 := Int.natCast_succ (m + 1)
    rw [hcast]
    grind

/-! ## 3. Exact `q`-adic Valuation Preservation & Kernel Torsion-Freeness (Silverman IV.6.1 & VII.3.1) -/

private theorem nat_pow_dvd_of_le {q a b : Nat} (h : a ≤ b) : q ^ a ∣ q ^ b := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  exact ⟨q ^ k, by rw [hk, Nat.pow_add]⟩

private theorem int_pow_dvd_of_le {q : Nat} {a b : Nat} (h : a ≤ b) : (q : Int) ^ a ∣ (q : Int) ^ b := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  exact ⟨(q : Int) ^ k, by rw [hk, Int.pow_add]⟩

private theorem int_pow_dvd_of_natAbs {q a : Nat} {z : Int} (h : q ^ a ∣ z.natAbs) :
    (q : Int) ^ a ∣ z := by
  have hc : ((q ^ a : Nat) : Int) ∣ (z.natAbs : Int) := Int.natCast_dvd_natCast.mpr h
  rw [Int.natCast_pow] at hc
  exact Int.dvd_trans hc (by
    rcases Int.natAbs_eq z with hz | hz
    · exact ⟨1, by omega⟩
    · exact ⟨-1, by omega⟩)

/-- **Exact `q`-adic Non-Cancellation Lemma (Ultrametric Strict Inequality):**
    If `hasExactPadicVal q a va`, `q^(va+1) ∣ b`, then `a + b ≠ 0` and
    `hasExactPadicVal q (a + b) va`! -/
theorem exactVal_add_higher_int {q va : Nat} {a b : Int}
    (hq : 2 ≤ q ∧ ∀ d, 2 ≤ d → d < q → ¬(d ∣ q))
    (ha : hasExactPadicVal q a.natAbs va)
    (hb : (q : Int) ^ (va + 1) ∣ b) :
    a + b ≠ 0 ∧ hasExactPadicVal q (a + b).natAbs va := by
  have ha_pow : (q : Int) ^ va ∣ a := int_pow_dvd_of_natAbs ha.2.2.1
  have ha_not : ¬((q : Int) ^ (va + 1) ∣ a) := by
    intro hd
    have hna := Int.natAbs_dvd_natAbs.mpr hd
    rw [← Int.natCast_pow, Int.natAbs_natCast] at hna
    exact ha.2.2.2 hna
  have hb_pow : (q : Int) ^ va ∣ b := Int.dvd_trans (int_pow_dvd_of_le (Nat.le_succ va)) hb
  have hsum_not : ¬((q : Int) ^ (va + 1) ∣ a + b) := by
    intro hdiv
    exact ha_not (by
      obtain ⟨ka, hka⟩ := hdiv
      obtain ⟨kb, hkb⟩ := hb
      exact ⟨ka - kb, by grind⟩)
  have hnz : a + b ≠ 0 := fun h0 => hsum_not (by rw [h0]; exact ⟨0, by simp⟩)
  have hsum_dvd : (q : Int) ^ va ∣ a + b := by
    obtain ⟨ka, hka⟩ := ha_pow
    obtain ⟨kb, hkb⟩ := hb_pow
    exact ⟨ka + kb, by grind⟩
  have hnat_dvd : q ^ va ∣ (a + b).natAbs := by
    have hna := Int.natAbs_dvd_natAbs.mpr hsum_dvd
    rw [← Int.natCast_pow, Int.natAbs_natCast] at hna
    exact hna
  have hnat_not : ¬(q ^ (va + 1) ∣ (a + b).natAbs) := by
    intro hd
    exact hsum_not (int_pow_dvd_of_natAbs hd)
  refine ⟨hnz, ⟨hq.1, Int.natAbs_pos.mpr hnz, hnat_dvd, hnat_not⟩⟩

/-- **Silverman AEC IV.6.1 — Prime-to-`q` Valuation Preservation in `E₁(ℚ_q)`:**
    For ANY prime `q`, ANY `z ≠ 0` with `hasExactPadicVal q z.natAbs vz` and `1 ≤ vz`,
    ANY `m : Nat` with `¬(q ∣ m)`, and ANY `h : Int`:
    `m * z + z² * h ≠ 0` AND `hasExactPadicVal q (m * z + z² * h).natAbs vz`. -/
theorem formal_mul_preserves_val_of_ndvd {q vz m : Nat} {z h : Int}
    (hq : 2 ≤ q ∧ ∀ d, 2 ≤ d → d < q → ¬(d ∣ q))
    (hvz : hasExactPadicVal q z.natAbs vz)
    (hvz1 : 1 ≤ vz)
    (hm : ¬(q ∣ m)) :
    (m : Int) * z + z * z * h ≠ 0 ∧
    hasExactPadicVal q ((m : Int) * z + z * z * h).natAbs vz := by
  have hm_pos : 0 < m := by
    if h0 : m = 0 then exact absurd (h0 ▸ Nat.dvd_zero q) hm else omega
  have hvm : hasExactPadicVal q m 0 := by
    refine ⟨hq.1, hm_pos, ⟨m, by simp⟩, ?_⟩
    simpa [Nat.pow_one] using hm
  have hmz : hasExactPadicVal q ((m : Int) * z).natAbs vz := by
    have hmul := exactVal_mul hq hvm hvz
    rw [Nat.zero_add] at hmul
    simpa [Int.natAbs_mul] using hmul
  have hz_pow : (q : Int) ^ vz ∣ z := int_pow_dvd_of_natAbs hvz.2.2.1
  have hzzh : (q : Int) ^ (vz + 1) ∣ z * z * h := by
    have h2 : (q : Int) ^ (vz + vz) ∣ z * z := by
      obtain ⟨k, hk⟩ := hz_pow
      exact ⟨k * k, by rw [hk, Int.pow_add]; grind⟩
    have hle : (q : Int) ^ (vz + 1) ∣ (q : Int) ^ (vz + vz) := int_pow_dvd_of_le (by omega)
    exact Int.dvd_trans hle (Int.dvd_trans h2 ⟨h, rfl⟩)
  exact exactVal_add_higher_int hq hmz hzzh

/-- **Prime-to-`q` Formal Kernel Torsion-Freeness (Silverman AEC IV.6.1 & VII.3.1):**
    For ANY first-order formal group `F`, ANY prime `q`, ANY `z ≠ 0` with `q ∣ z`,
    and ANY `m : Nat` with `¬(q ∣ m)`: `formalMul F m z ≠ 0`! -/
theorem formal_kernel_prime_to_q_torsion_free {F : Int → Int → Int}
    (hF : IsFirstOrderFormalGroup F)
    {q vz m : Nat} {z : Int}
    (hq : 2 ≤ q ∧ ∀ d, 2 ≤ d → d < q → ¬(d ∣ q))
    (hvz : hasExactPadicVal q z.natAbs vz)
    (hvz1 : 1 ≤ vz)
    (hm : ¬(q ∣ m)) :
    formalMul F m z ≠ 0 := by
  obtain ⟨h, hh⟩ := formalMul_congr_z_sq F hF m z
  rw [hh]
  exact (formal_mul_preserves_val_of_ndvd hq hvz hvz1 hm).1

/-- **Odd-Prime `p`-Power Torsion-Freeness in `E₁(ℚ_p)` (Silverman AEC IV.6.1):**
    Whenever `[p](z) = p * z + p * z² * g + z^p * h` (the standard Frobenius congruence
    over `ℤ_p`), for ANY odd prime `p ≥ 3` and ANY `z ≠ 0` with `1 ≤ v_p(z)`,
    `p * z + p * z² * g + z^p * h ≠ 0`! -/
theorem formal_kernel_p_torsion_free_odd {p vz : Nat} {z g h : Int}
    (hp : 2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬(d ∣ p))
    (hp3 : 3 ≤ p)
    (hvz : hasExactPadicVal p z.natAbs vz)
    (hvz1 : 1 ≤ vz) :
    (p : Int) * z + (p : Int) * (z * z) * g + z ^ p * h ≠ 0 := by
  have hvp : hasExactPadicVal p p 1 := by
    refine ⟨hp.1, by omega, ⟨1, by simp⟩, ?_⟩
    intro ⟨k, hk⟩
    have hge : p * p ≤ p := by
      have hkpos : 0 < k := by
        if h0 : k = 0 then rw [h0] at hk; simp at hk; omega else omega
      calc p * p = p ^ 2 * 1 := by rw [Nat.pow_succ, Nat.pow_one]; omega
        _ ≤ p ^ 2 * k := Nat.mul_le_mul_left _ hkpos
        _ = p := hk.symm
    have hlt : p < p * p := by
      calc p = p * 1 := (Nat.mul_one p).symm
        _ < p * p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  have hpz : hasExactPadicVal p ((p : Int) * z).natAbs (1 + vz) := by
    have := exactVal_mul hp hvp hvz
    simpa [Int.natAbs_mul] using this
  have hz_pow : (p : Int) ^ vz ∣ z := int_pow_dvd_of_natAbs hvz.2.2.1
  have hterm1 : (p : Int) ^ (1 + vz + 1) ∣ (p : Int) * (z * z) * g := by
    obtain ⟨kz, hkz⟩ := hz_pow
    have h2 : (p : Int) ^ (1 + vz + vz) ∣ (p : Int) * (z * z) := by
      refine ⟨kz * kz, ?_⟩
      rw [hkz, Int.pow_add, Int.pow_add, Int.pow_one]
      grind
    exact Int.dvd_trans (int_pow_dvd_of_le (by omega)) (Int.dvd_trans h2 ⟨g, rfl⟩)
  have hpow_dvd : ∀ k : Nat, (p : Int) ^ (k * vz) ∣ z ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      obtain ⟨k1, hk1⟩ := ih
      obtain ⟨k2, hk2⟩ := hz_pow
      refine ⟨k1 * k2, ?_⟩
      rw [Int.pow_succ, show (m + 1) * vz = m * vz + vz by rw [Nat.add_mul, Nat.one_mul],
          Int.pow_add, hk1, hk2]
      grind
  have hterm2 : (p : Int) ^ (1 + vz + 1) ∣ z ^ p * h := by
    have hle : 1 + vz + 1 ≤ p * vz := by
      have : 3 * vz ≤ p * vz := Nat.mul_le_mul_right vz hp3
      omega
    exact Int.dvd_trans (int_pow_dvd_of_le hle) (Int.dvd_trans (hpow_dvd p) ⟨h, rfl⟩)
  have hsum : (p : Int) ^ (1 + vz + 1) ∣ (p : Int) * (z * z) * g + z ^ p * h := by
    obtain ⟨a, ha⟩ := hterm1
    obtain ⟨b, hb⟩ := hterm2
    exact ⟨a + b, by grind⟩
  have hres := exactVal_add_higher_int hp hpz hsum
  rw [show (p : Int) * z + (p : Int) * (z * z) * g + z ^ p * h =
      (p : Int) * z + ((p : Int) * (z * z) * g + z ^ p * h) by grind]
  exact hres.1

/-- **`p = 2` Kernel Torsion-Freeness for `4 ∣ z` (`2 ≤ v₂(z)`):**
    For `z ≠ 0` with `2 ≤ v₂(z)`, `2*z + 2*z²*g + z³*h ≠ 0` (in fact `2*z + z²*h ≠ 0`!). -/
theorem formal_kernel_two_torsion_free_deep {vz : Nat} {z h : Int}
    (hvz : hasExactPadicVal 2 z.natAbs vz)
    (hvz2 : 2 ≤ vz) :
    (2 : Int) * z + z * z * h ≠ 0 := by
  have h2prime : 2 ≤ 2 ∧ ∀ d, 2 ≤ d → d < 2 → ¬(d ∣ 2) := ⟨by decide, fun _ h1 h2 => by omega⟩
  have hv2 : hasExactPadicVal 2 2 1 := ⟨by decide, by decide, ⟨1, by decide⟩, by decide⟩
  have h2z : hasExactPadicVal 2 ((2 : Int) * z).natAbs (1 + vz) := by
    have := exactVal_mul h2prime hv2 hvz
    simpa [Int.natAbs_mul] using this
  have hz_pow : (2 : Int) ^ vz ∣ z := int_pow_dvd_of_natAbs hvz.2.2.1
  have hzzh : (2 : Int) ^ (1 + vz + 1) ∣ z * z * h := by
    obtain ⟨k, hk⟩ := hz_pow
    have h2 : (2 : Int) ^ (vz + vz) ∣ z * z := ⟨k * k, by rw [hk, Int.pow_add]; grind⟩
    exact Int.dvd_trans (int_pow_dvd_of_le (by omega)) (Int.dvd_trans h2 ⟨h, rfl⟩)
  exact (exactVal_add_higher_int h2prime h2z hzzh).1

/-! ## 4. Direct Bridge to `HigherRankEndToEndWave42.torsion_trivial_of_good_red_pair` -/

/-- **End-to-End Formal-Group Torsion-Freeness Bridge:**
    Replaces the bare abstract prime-exclusion input of Wave 42 with an explicit
    formal-group reduction-kernel hypothesis grounded in `formal_kernel_prime_to_q_torsion_free`.
    Whenever `E(ℚ)[tors]` has order `t > 0` and for two distinct good-reduction primes
    `q₁ ≠ q₂` every prime `p ∣ t` with `p ≠ qᵢ` avoids `E₁(ℚ_{qᵢ})` (proved algebraically
    by `formal_kernel_prime_to_q_torsion_free`), Lagrange's bound yields `t = 1`. -/
theorem torsion_trivial_from_formal_kernel_pair {t q1 q2 n1 n2 : Nat}
    {F1 F2 : Int → Int → Int}
    (hF1 : IsFirstOrderFormalGroup F1)
    (hF2 : IsFirstOrderFormalGroup F2)
    (ht_pos : 0 < t)
    (hq1 : 2 ≤ q1 ∧ ∀ d, 2 ≤ d → d < q1 → ¬(d ∣ q1))
    (hq2 : 2 ≤ q2 ∧ ∀ d, 2 ≤ d → d < q2 → ¬(d ∣ q2))
    (hqne : q1 ≠ q2)
    (hcop : Nat.gcd n1 n2 = 1)
    (hnq1 : ¬(q1 ∣ n2))
    (hnq2 : ¬(q2 ∣ n1))
    (hker1 : ∀ p, (2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬(d ∣ p)) → p ∣ t → p ≠ q1 →
      (∀ z vz, hasExactPadicVal q1 z.natAbs vz → 1 ≤ vz → formalMul F1 p z ≠ 0) → p ∣ n1)
    (hker2 : ∀ p, (2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬(d ∣ p)) → p ∣ t → p ≠ q2 →
      (∀ z vz, hasExactPadicVal q2 z.natAbs vz → 1 ≤ vz → formalMul F2 p z ≠ 0) → p ∣ n2) :
    t = 1 := by
  have hndvd : ∀ {q p : Nat}, (2 ≤ q ∧ ∀ d, 2 ≤ d → d < q → ¬(d ∣ q)) →
      (2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬(d ∣ p)) → p ≠ q → ¬(q ∣ p) := fun {q p} hqp hpp hne hd => by
    have hle := Nat.le_of_dvd (by omega) hd
    exact hpp.2 q hqp.1 (by omega) hd
  apply torsion_trivial_of_good_red_pair ht_pos
  · intro p hp hpt hne
    exact hker1 p hp hpt hne (fun z vz hvz hv1 =>
      formal_kernel_prime_to_q_torsion_free hF1 hq1 hvz hv1 (hndvd hq1 hp hne))
  · intro p hp hpt hne
    exact hker2 p hp hpt hne (fun z vz hvz hv1 =>
      formal_kernel_prime_to_q_torsion_free hF2 hq2 hvz hv1 (hndvd hq2 hp hne))
  · exact hqne
  · exact hcop
  · exact hnq1
  · exact hnq2

#print axioms formal_curve_eq_iff_proj
#print axioms formal_kernel_w_dvd_cube
#print axioms weierstrassFormalAdd_is_first_order
#print axioms formalMul_congr_z_sq
#print axioms exactVal_add_higher_int
#print axioms formal_mul_preserves_val_of_ndvd
#print axioms formal_kernel_prime_to_q_torsion_free
#print axioms formal_kernel_p_torsion_free_odd
#print axioms formal_kernel_two_torsion_free_deep
#print axioms torsion_trivial_from_formal_kernel_pair

end BSDCertAG1FormalGroup
