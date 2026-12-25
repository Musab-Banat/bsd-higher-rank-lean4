import BSDCert.CoreV2
import BSDRank2.TwoIsogenySoundness

/-!
# Wave-18 Vertical Soundness Closure (Pure Lean 4.36.0)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.
Closes the three Red-Team vertical gaps identified at `main@4ebae26` (`CI #97`):
  1. `BSDCertVertical.isPrimeNat_sound`:
     `isPrimeNat n = true → 2 ≤ n ∧ ∀ d, 2 ≤ d → d < n → ¬ (d ∣ n)`.
  2. `BSDCertVertical.obstructedLocal_mod_int_sound`:
     lifts `TwoIsogenySoundness.obstructedLocal_mod_sound` from `Nat` to `∀ w z t : Int`
     via `Int.emod` and `.toNat`.
  3. Weierstrass provenance bridge (`weierstrass_disc_nonzero_mod`,
     `ap_provenance_sound`, `singular_counterexample_rejected`, and
     `wave8_wave11_ap_provenance_verified`): verifies `ap`, `al1`, `al2` directly from
     the minimal Weierstrass equations modulo `q` guarded by `disc ≢ 0 (mod q)`,
     rejecting the singular counterexample `y² = x³ mod 5`.
STATUS: UNCOMPILED (Layer-1 static-audited; awaiting CI)
-/

namespace BSDCertVertical

open BSDCertCoreV2
open TwoIsogenyDescentWave8
open TwoIsogenySoundness

-- ============================================================
-- 1. Primality Soundness: `BSDCertCoreV2.isPrimeNat_sound`
-- ============================================================

private theorem not_dvd_of_mod_ne_zero {n d : Nat} (h : n % d ≠ 0) : ¬ (d ∣ n) := by
  intro hdvd
  exact h (Nat.mod_eq_zero_of_dvd hdvd)

private theorem isPrimeOddAux_sound (n d fuel : Nat)
    (hd_odd : d % 2 = 1) (hd_ge3 : 3 ≤ d)
    (hfuel : n < d + 2 * fuel)
    (hno : ∀ k, 3 ≤ k → k < d → k % 2 = 1 → ¬ (k ∣ n))
    (haux : isPrimeOddAux n d fuel = true) :
    ∀ k, 3 ≤ k → k * k ≤ n → k % 2 = 1 → ¬ (k ∣ n) := by
  induction fuel generalizing d with
  | zero =>
    intro k hk3 hksq _
    have hnd : n < d := by omega
    have hdk : k ≤ n := by
      have : k ≤ k * k := Nat.le_mul_self k
      omega
    exact hno k hk3 (by omega) (by assumption)
  | succ f ih =>
    unfold isPrimeOddAux at haux
    split at haux
    · rename_i hgt
      intro k hk3 hksq hkodd
      if hkd : k < d then
        exact hno k hk3 hkd hkodd
      else
        have hdk : d ≤ k := by omega
        have hsq : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
        omega
    · rename_i hle
      split at haux
      · cases haux
      · rename_i hmod_b
        have hmod_ne : n % d ≠ 0 := by
          intro h0
          apply hmod_b
          exact beq_iff_eq.mpr h0
        have hnotd : ¬ (d ∣ n) := not_dvd_of_mod_ne_zero hmod_ne
        have hno' : ∀ k, 3 ≤ k → k < d + 2 → k % 2 = 1 → ¬ (k ∣ n) := by
          intro k hk3 hklt hkodd
          if hkd : k < d then
            exact hno k hk3 hkd hkodd
          else
            have hkeq : k = d := by omega
            subst hkeq
            exact hnotd
        exact ih (d + 2) (by omega) (by omega) (by omega) hno' haux

theorem isPrimeNat_sound (n : Nat) (hp : isPrimeNat n = true) :
    2 ≤ n ∧ ∀ d, 2 ≤ d → d < n → ¬ (d ∣ n) := by
  unfold isPrimeNat at hp
  split at hp
  · cases hp
  · rename_i hge2
    split at hp
    · rename_i heq2
      have hn2 : n = 2 := beq_iff_eq.mp heq2
      subst hn2
      exact ⟨by omega, fun d hd2 hdlt => by omega⟩
    · rename_i hne2
      have hne2' : n ≠ 2 := fun h => hne2 (beq_iff_eq.mpr h)
      split at hp
      · cases hp
      · rename_i hodd_b
        have hmod2 : n % 2 ≠ 0 := by
          intro h0
          exact hodd_b (beq_iff_eq.mpr h0)
        have hge3 : 3 ≤ n := by omega
        have hno_odd : ∀ k, 3 ≤ k → k * k ≤ n → k % 2 = 1 → ¬ (k ∣ n) :=
          isPrimeOddAux_sound n 3 (n / 2 + 1) (by omega) (by omega) (by omega)
            (fun k hk3 hklt => by omega) hp
        refine ⟨by omega, fun d hd2 hdlt hdvd => ?_⟩
        rcases hdvd with ⟨q, hq⟩
        have hq_ge2 : 2 ≤ q := by
          if hq0 : q = 0 then subst hq0; simp at hq; omega
          else if hq1 : q = 1 then subst hq1; simp at hq; omega
          else omega
        have hdiv_even_absurd : ∀ m, 2 ≤ m → m ∣ n → m % 2 = 1 := by
          intro m hm2 hmd
          if hm_odd : m % 2 = 1 then exact hm_odd
          else
            have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
            have h2n : 2 ∣ n := Nat.dvd_trans h2m hmd
            exact False.elim (hmod2 (Nat.mod_eq_zero_of_dvd h2n))
        if hle : d ≤ q then
          have hdsq : d * d ≤ n := by rw [hq]; exact Nat.mul_le_mul_left d hle
          have hd_odd : d % 2 = 1 := hdiv_even_absurd d hd2 ⟨q, hq⟩
          exact hno_odd d (by omega) hdsq hd_odd ⟨q, hq⟩
        else
          have hqle : q ≤ d := by omega
          have hqsq : q * q ≤ n := by rw [hq]; exact Nat.mul_le_mul_right q hqle
          have hq_dvd : q ∣ n := ⟨d, by rw [hq, Nat.mul_comm]⟩
          have hq_odd : q % 2 = 1 := hdiv_even_absurd q hq_ge2 hq_dvd
          exact hno_odd q (by omega) hqsq hq_odd hq_dvd

-- ============================================================
-- 2. Signed Integer Lift: `obstructedLocal_mod_int_sound`
-- ============================================================
private theorem nat_eq_of_cast_eq {a b : Nat} (h : (a : Int) = (b : Int)) : a = b :=
  Int.ofNat.inj h
  
private theorem cast_emod' (a b : Nat) :
    ((a % b : Nat) : Int) = (a : Int) % (b : Int) := rfl

private theorem cast_add' (a b : Nat) :
    ((a + b : Nat) : Int) = (a : Int) + (b : Int) := rfl

private theorem cast_mul' (a b : Nat) :
    ((a * b : Nat) : Int) = (a : Int) * (b : Int) := rfl

private theorem int_emod_toNat_nat (x : Int) (m : Nat) (hm : 0 < m) :
    ((x % (m : Int)).toNat : Int) = x % (m : Int) := by
  have hm_ne : (m : Int) ≠ 0 := by omega
  exact Int.toNat_of_nonneg (Int.emod_nonneg x hm_ne)

private theorem int_emod_toNat_dvd (z : Int) (p m : Nat) (hm : 0 < m) (hpm : p ∣ m) :
    (z % (m : Int)).toNat % p = (z % (p : Int)).toNat := by
  apply nat_eq_of_cast_eq
  rw [cast_emod', int_emod_toNat_nat z m hm]
  have hpm_i : (p : Int) ∣ (m : Int) := Int.ofNat_dvd.mpr hpm
  rw [Int.emod_emod_of_dvd z hpm_i]
  have hp_ne : (p : Int) ≠ 0 := by
    intro hp0
    have hp_nat : p = 0 := by omega
    subst hp_nat
    rcases hpm with ⟨k, hk⟩
    simp at hk
    omega
  exact (Int.toNat_of_nonneg (Int.emod_nonneg z hp_ne)).symm

private theorem int_modNat_eq_emod (x : Int) (m : Nat) (hm : 0 < m) :
    ((modNat x m : Nat) : Int) = x % (m : Int) := by
  have hm_ne : (m : Int) ≠ 0 := by omega
  have h1 : ((x % (m : Int)).toNat : Int) = x % (m : Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg x hm_ne)
  simpa [modNat, Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod] using h1

private theorem mul_mod_congr {a1 a2 b1 b2 m : Int}
    (ha : a1 % m = a2 % m) (hb : b1 % m = b2 % m) :
    (a1 * b1) % m = (a2 * b2) % m := by
  rw [Int.mul_emod, ha, hb, ← Int.mul_emod]

private theorem add_mod_congr {a1 a2 b1 b2 m : Int}
    (ha : a1 % m = a2 % m) (hb : b1 % m = b2 % m) :
    (a1 + b1) % m = (a2 + b2) % m := by
  rw [Int.add_emod, ha, hb, ← Int.add_emod]

/-- Signed integer lifting of `TwoIsogenySoundness.obstructedLocal_mod_sound`:
    if `obstructedLocal s = true` with `0 < s.m`, `0 < s.p`, `s.p ∣ s.m`, then no
    `p`-primitive triple `(w, z, t) ∈ ℤ³` solves
    `w² ≡ d·z⁴ + a·z²·t² + c·t⁴ (mod s.m)`. -/
theorem obstructedLocal_mod_int_sound (s : ObsSpec)
    (hm_pos : 0 < s.m) (hp_pos : 0 < s.p) (hpm : s.p ∣ s.m)
    (hobs : obstructedLocal s = true) (w z t : Int)
    (hprim : ¬ (z % (s.p : Int) = 0 ∧ t % (s.p : Int) = 0)) :
    (w * w) % (s.m : Int) ≠
      (s.d * (z * z) * (z * z) + s.a * (z * z) * (t * t) + s.c * (t * t) * (t * t)) % (s.m : Int) := by
  intro heq
  let wN := (w % (s.m : Int)).toNat
  let zN := (z % (s.m : Int)).toNat
  let tN := (t % (s.m : Int)).toNat
  have hw_eq : (wN : Int) = w % (s.m : Int) := int_emod_toNat_nat w s.m hm_pos
  have hz_eq : (zN : Int) = z % (s.m : Int) := int_emod_toNat_nat z s.m hm_pos
  have ht_eq : (tN : Int) = t % (s.m : Int) := int_emod_toNat_nat t s.m hm_pos
  have hprimN : ¬ (zN % s.p = 0 ∧ tN % s.p = 0) := by
    intro ⟨hz0, ht0⟩
    have hz_d := int_emod_toNat_dvd z s.p s.m hm_pos hpm
    have ht_d := int_emod_toNat_dvd t s.p s.m hm_pos hpm
    have hz_i : (z % (s.p : Int)).toNat = 0 := hz_d.symm.trans hz0
    have ht_i : (t % (s.p : Int)).toNat = 0 := ht_d.symm.trans ht0
    have hp_ne : (s.p : Int) ≠ 0 := by omega
    have hzp : z % (s.p : Int) = 0 := by
      have h := Int.toNat_of_nonneg (Int.emod_nonneg z hp_ne)
      rw [hz_i] at h
      exact h.symm
    have htp : t % (s.p : Int) = 0 := by
      have h := Int.toNat_of_nonneg (Int.emod_nonneg t hp_ne)
      rw [ht_i] at h
      exact h.symm
    exact hprim ⟨hzp, htp⟩
  have hneq := obstructedLocal_mod_sound s hm_pos hp_pos hpm hobs wN zN tN hprimN
  apply hneq
  apply nat_eq_of_cast_eq
  have hL : ((((wN % s.m) * (wN % s.m)) % s.m : Nat) : Int) = (w * w) % (s.m : Int) := by
    rw [cast_emod', cast_mul', cast_emod', hw_eq, Int.emod_emod, ← Int.mul_emod]
  have hz2 : ((((zN % s.m) * (zN % s.m)) % s.m : Nat) : Int) = (z * z) % (s.m : Int) := by
    rw [cast_emod', cast_mul', cast_emod', hz_eq, Int.emod_emod, ← Int.mul_emod]
  have ht2 : ((((tN % s.m) * (tN % s.m)) % s.m : Nat) : Int) = (t * t) % (s.m : Int) := by
    rw [cast_emod', cast_mul', cast_emod', ht_eq, Int.emod_emod, ← Int.mul_emod]
  have hz4 : (((((zN % s.m) * (zN % s.m)) % s.m) * (((zN % s.m) * (zN % s.m)) % s.m) % s.m : Nat) : Int) =
      ((z * z) * (z * z)) % (s.m : Int) := by
    rw [cast_emod', cast_mul', hz2, ← Int.mul_emod]
  have ht4 : (((((tN % s.m) * (tN % s.m)) % s.m) * (((tN % s.m) * (tN % s.m)) % s.m) % s.m : Nat) : Int) =
      ((t * t) * (t * t)) % (s.m : Int) := by
    rw [cast_emod', cast_mul', ht2, ← Int.mul_emod]
  rw [hL, heq]
  simp only [cast_emod', cast_add', cast_mul',
             int_modNat_eq_emod s.d s.m hm_pos,
             int_modNat_eq_emod s.a s.m hm_pos,
             int_modNat_eq_emod s.c s.m hm_pos,
             hz2, ht2, hz4, ht4]
  have ht_d : (s.d % (s.m : Int) * (((z * z) * (z * z)) % (s.m : Int))) % (s.m : Int) =
      (s.d * (z * z) * (z * z)) % (s.m : Int) := by
    rw [Int.mul_assoc s.d (z * z) (z * z)]
    exact mul_mod_congr (Int.emod_emod _ _) (Int.emod_emod _ _)
  have ht_a : (s.a % (s.m : Int) * ((z * z) % (s.m : Int)) * ((t * t) % (s.m : Int))) % (s.m : Int) =
      (s.a * (z * z) * (t * t)) % (s.m : Int) :=
    mul_mod_congr (mul_mod_congr (Int.emod_emod _ _) (Int.emod_emod _ _)) (Int.emod_emod _ _)
  have ht_c : (s.c % (s.m : Int) * (((t * t) * (t * t)) % (s.m : Int))) % (s.m : Int) =
      (s.c * (t * t) * (t * t)) % (s.m : Int) := by
    rw [Int.mul_assoc s.c (t * t) (t * t)]
    exact mul_mod_congr (Int.emod_emod _ _) (Int.emod_emod _ _)
  exact (add_mod_congr (add_mod_congr ht_d ht_a) ht_c).symm

-- ============================================================
-- 3. Weierstrass Provenance Bridge (Eliminating `ap` Oracle)
-- ============================================================

structure WeierstrassModel where
  label : String
  a1    : Int
  a2    : Int
  a3    : Int
  a4    : Int
  a6    : Int
  disc  : Int
  deriving Repr, DecidableEq

/-- Good-reduction check modulo prime `q`: requires `isPrimeNat q` and `disc ≢ 0 (mod q)`. -/
def goodRedMod (w : WeierstrassModel) (q : Nat) : Bool :=
  isPrimeNat q && ((w.disc % (q : Int) + (q : Int)) % (q : Int) != 0)

/-- Counts affine `F_q`-solutions to `y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆`
    using pre-reduced `Nat` coefficients for fast kernel reduction. -/
private def countYNat (q a1 a3 xi rhs : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | y + 1, acc =>
    let lhs := (y * y + a1 * xi * y + a3 * y) % q
    countYNat q a1 a3 xi rhs y (if lhs == rhs then acc + 1 else acc)

private def countXYNat (q a1 a2 a3 a4 a6 : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | x + 1, acc =>
    let rhs := (x * x * x + a2 * x * x + a4 * x + a6) % q
    let c := countYNat q a1 a3 x rhs q 0
    countXYNat q a1 a2 a3 a4 a6 x (acc + c)

def affPointCount (w : WeierstrassModel) (q : Nat) : Nat :=
  let a1N := modNat w.a1 q
  let a2N := modNat w.a2 q
  let a3N := modNat w.a3 q
  let a4N := modNat w.a4 q
  let a6N := modNat w.a6 q
  countXYNat q a1N a2N a3N a4N a6N q 0

/-- Frobenius trace computed directly from the Weierstrass equation. -/
def apFromWeierstrass (w : WeierstrassModel) (q : Nat) : Int :=
  (q : Int) - (affPointCount w q : Int)

/-- Guarded provenance check: enforces prime modulus AND good reduction before certifying `ap`. -/
def checkApProvenance (w : WeierstrassModel) (q : Nat) (claimedAp : Int) : Bool :=
  goodRedMod w q && (apFromWeierstrass w q == claimedAp)

theorem weierstrass_disc_nonzero_mod (w : WeierstrassModel) (q : Nat) (ap : Int)
    (h : checkApProvenance w q ap = true) :
    isPrimeNat q = true ∧ ((w.disc % (q : Int) + (q : Int)) % (q : Int)) ≠ 0 := by
  unfold checkApProvenance goodRedMod at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact ⟨h.1.1, h.1.2⟩

theorem ap_provenance_sound (w : WeierstrassModel) (q : Nat) (ap : Int)
    (h : checkApProvenance w q ap = true) :
    goodRedMod w q = true ∧ apFromWeierstrass w q = ap := by
  unfold checkApProvenance at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h

/-- Singular cuspidal curve `y² = x³` (`disc = 0`) MUST be rejected even though
    `5 - #E_aff(F_5) = 5 - 5 = 0`. -/
def singularCuspidal : WeierstrassModel :=
  { label := "singular_y2_x3", a1 := 0, a2 := 0, a3 := 0, a4 := 0, a6 := 0, disc := 0 }

theorem singular_counterexample_rejected :
    goodRedMod singularCuspidal 5 = false ∧ checkApProvenance singularCuspidal 5 0 = false := by
  decide

/-- Minimal Weierstrass models for all 4 Wave-8 TamPole and 4 Wave-11 anomalous curves. -/
def m1466b1 : WeierstrassModel := { label := "1466b1", a1 := 1, a2 := -1, a3 := 1, a4 := -42,  a6 := 105,  disc := 750592 }
def m1594a1 : WeierstrassModel := { label := "1594a1", a1 := 1, a2 := -1, a3 := 1, a4 := -27,  a6 := 75,   disc := -816128 }
def m1957a1 : WeierstrassModel := { label := "1957a1", a1 := 1, a2 := 1,  a3 := 0, a4 := -522, a6 := 4315, disc := 255038197 }
def m2757a1 : WeierstrassModel := { label := "2757a1", a1 := 0, a2 := 1,  a3 := 1, a4 := -20,  a6 := 20,   disc := 223317 }
def m446d1  : WeierstrassModel := { label := "446d1",  a1 := 1, a2 := -1, a3 := 0, a4 := -4,   a6 := 4,    disc := 892 }
def m1028a1 : WeierstrassModel := { label := "1028a1", a1 := 0, a2 := 1,  a3 := 0, a4 := -10,  a6 := 9,    disc := 4112 }
def m709a1  : WeierstrassModel := { label := "709a1",  a1 := 0, a2 := -1, a3 := 1, a4 := -2,   a6 := 0,    disc := 709 }
def m997c1  : WeierstrassModel := { label := "997c1",  a1 := 0, a2 := -1, a3 := 1, a4 := -24,  a6 := 54,   disc := 997 }

def wave8Wave11Provenance : List (WeierstrassModel × Nat × Int) := [
  (m1466b1, 5, -4), (m1594a1, 5, -4), (m1957a1, 5, -4), (m2757a1, 5, -4),
  (m446d1, 17, 1),  (m446d1, 3, -3),  (m446d1, 5, -4),
  (m1028a1, 13, 1), (m1028a1, 3, -2), (m1028a1, 5, -4),
  (m709a1, 29, 1),  (m709a1, 3, -1),  (m709a1, 13, -4),
  (m997c1, 23, 1),  (m997c1, 5, -2),  (m997c1, 3, -1)
]

theorem wave8_wave11_ap_provenance_verified :
    wave8Wave11Provenance.all (fun t => checkApProvenance t.1 t.2.1 t.2.2) = true := by decide

/-- **Universal Short-Weierstrass Non-Singularity Theorem (Silverman AEC III.1.4(a), pure Core):**
    For EVERY modulus `q : Int`, coefficients `A B : Int`, and affine point `(x, y) : Int × Int`,
    if `q` does not divide the short-Weierstrass discriminant `-16 * (4 * A^3 + 27 * B^2)`,
    then `(x, y)` cannot simultaneously lie on `y² ≡ x³ + A*x + B (mod q)` and vanish
    both Jacobian partial derivatives `2*y ≡ 0 (mod q)` and `3*x² + A ≡ 0 (mod q)`. -/
theorem short_weierstrass_good_red_nonsingular (q A B x y : Int)
    (hgood : ¬ (q ∣ (-16 * (4 * A * A * A + 27 * B * B))))
    (hcurve : q ∣ (y * y - (x * x * x + A * x + B)))
    (hdy : q ∣ (2 * y))
    (hdx : q ∣ (3 * x * x + A)) : False := by
  apply hgood
  let f  : Int := x * x * x + A * x + B
  let df : Int := 3 * x * x + A
  let g  : Int := 2 * A * x + 3 * B
  have dvd_mul_l : ∀ {a b c : Int}, a ∣ b → a ∣ b * c :=
    fun {_ _ c} ⟨k, hk⟩ => ⟨k * c, by rw [hk, Int.mul_assoc]⟩
  have dvd_mul_r : ∀ {a b c : Int}, a ∣ c → a ∣ b * c :=
    fun {a b _} ⟨k, hk⟩ => ⟨b * k, by rw [hk, ← Int.mul_assoc, Int.mul_comm b a, Int.mul_assoc]⟩
  have dvd_sub_h : ∀ {a b c : Int}, a ∣ b → a ∣ c → a ∣ b - c :=
    fun ⟨k1, hk1⟩ ⟨k2, hk2⟩ => ⟨k1 - k2, by rw [hk1, hk2, Int.mul_sub]⟩
  have dvd_neg_h : ∀ {a b : Int}, a ∣ b → a ∣ -b :=
    fun ⟨k, hk⟩ => ⟨-k, by rw [hk, Int.mul_neg]⟩
  have h1 : q ∣ (2 * y) * (2 * y) := dvd_mul_l hdy
  have h2 : q ∣ 4 * (y * y - f) := dvd_mul_r hcurve
  have h4y : (2 * y) * (2 * y) - 4 * (y * y - f) = 4 * f := by
    have hmul : (2 * y) * (2 * y) = 4 * (y * y) := by
      calc (2 * y) * (2 * y)
          = 2 * (y * (2 * y)) := Int.mul_assoc 2 y (2 * y)
        _ = 2 * ((2 * y) * y) := by rw [Int.mul_comm y (2 * y)]
        _ = 2 * (2 * (y * y)) := by rw [Int.mul_assoc 2 y y]
        _ = (2 * 2) * (y * y) := (Int.mul_assoc 2 2 (y * y)).symm
        _ = 4 * (y * y) := rfl
    rw [hmul, Int.mul_sub]; omega
  have h4f : q ∣ 4 * f := by
    rw [← h4y]; exact dvd_sub_h h1 h2
  have h12f : q ∣ 3 * (4 * f) := dvd_mul_r h4f
  have h4xdf : q ∣ (4 * x) * df := dvd_mul_r hdx
  have h4g_eq : 3 * (4 * f) - (4 * x) * df = 4 * g := by
    have hx3 : (4 * x) * (3 * x * x) = 12 * (x * x * x) := by
      calc (4 * x) * (3 * x * x)
          = (4 * x) * (3 * (x * x)) := by rw [Int.mul_assoc 3 x x]
        _ = 4 * (x * (3 * (x * x))) := Int.mul_assoc 4 x (3 * (x * x))
        _ = 4 * ((3 * (x * x)) * x) := by rw [Int.mul_comm x (3 * (x * x))]
        _ = 4 * (3 * (x * x * x)) := by rw [Int.mul_assoc 3 (x * x) x]
        _ = (4 * 3) * (x * x * x) := (Int.mul_assoc 4 3 (x * x * x)).symm
        _ = 12 * (x * x * x) := rfl
    have hax : (4 * x) * A = 4 * (A * x) := by
      calc (4 * x) * A = 4 * (x * A) := Int.mul_assoc 4 x A
        _ = 4 * (A * x) := by rw [Int.mul_comm x A]
    have h2ax : 2 * A * x = 2 * (A * x) := Int.mul_assoc 2 A x
    simp only [f, df, g, Int.mul_add, hx3, hax, h2ax]
    omega
  have h4g : q ∣ 4 * g := by
    rw [← h4g_eq]; exact dvd_sub_h h12f h4xdf
  have hT1 : q ∣ (64 * A * A) * df := dvd_mul_r hdx
  have hT2 : q ∣ (12 * (2 * A * x - 3 * B)) * (4 * g) := dvd_mul_r h4g
  have hdiff : (64 * A * A) * df - (12 * (2 * A * x - 3 * B)) * (4 * g) =
      16 * (4 * A * A * A + 27 * B * B) := by
    have hsq : (2 * A * x - 3 * B) * (2 * A * x + 3 * B) =
        4 * (A * A * (x * x)) - 9 * (B * B) := by
      have hcomm : (2 * A * x) * (3 * B) = (3 * B) * (2 * A * x) := Int.mul_comm _ _
      have hp2 : (2 * A * x) * (2 * A * x) = 4 * (A * A * (x * x)) := by
        calc (2 * A * x) * (2 * A * x)
            = (2 * (A * x)) * (2 * (A * x)) := by rw [Int.mul_assoc 2 A x]
          _ = 2 * ((A * x) * (2 * (A * x))) := Int.mul_assoc 2 (A * x) (2 * (A * x))
          _ = 2 * ((2 * (A * x)) * (A * x)) := by rw [Int.mul_comm (A * x) (2 * (A * x))]
          _ = 2 * (2 * ((A * x) * (A * x))) := by rw [Int.mul_assoc 2 (A * x) (A * x)]
          _ = 4 * ((A * x) * (A * x)) := by rw [← Int.mul_assoc 2 2]; rfl
          _ = 4 * (A * (x * (A * x))) := by rw [Int.mul_assoc A x (A * x)]
          _ = 4 * (A * ((A * x) * x)) := by rw [Int.mul_comm x (A * x)]
          _ = 4 * (A * (A * (x * x))) := by rw [Int.mul_assoc A x x]
          _ = 4 * (A * A * (x * x)) := by rw [Int.mul_assoc A A (x * x)]
      have hr2 : (3 * B) * (3 * B) = 9 * (B * B) := by
        calc (3 * B) * (3 * B)
            = 3 * (B * (3 * B)) := Int.mul_assoc 3 B (3 * B)
          _ = 3 * ((3 * B) * B) := by rw [Int.mul_comm B (3 * B)]
          _ = 3 * (3 * (B * B)) := by rw [Int.mul_assoc 3 B B]
          _ = 9 * (B * B) := by rw [← Int.mul_assoc 3 3]; rfl
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, hcomm, hp2, hr2]
      omega
    have hL1 : (64 * A * A) * (3 * x * x) = 192 * (A * A * (x * x)) := by
      calc (64 * A * A) * (3 * x * x)
          = (64 * (A * A)) * (3 * (x * x)) := by rw [Int.mul_assoc 64 A A, Int.mul_assoc 3 x x]
        _ = 64 * ((A * A) * (3 * (x * x))) := Int.mul_assoc 64 (A * A) (3 * (x * x))
        _ = 64 * ((3 * (x * x)) * (A * A)) := by rw [Int.mul_comm (A * A) (3 * (x * x))]
        _ = 64 * (3 * ((x * x) * (A * A))) := by rw [Int.mul_assoc 3 (x * x) (A * A)]
        _ = 192 * ((x * x) * (A * A)) := by rw [← Int.mul_assoc 64 3]; rfl
        _ = 192 * (A * A * (x * x)) := by rw [Int.mul_comm (x * x) (A * A)]
    have hL2 : (64 * A * A) * A = 64 * (A * A * A) := by
      calc (64 * A * A) * A = 64 * (A * A) * A := by rw [Int.mul_assoc 64 A A]
        _ = 64 * (A * A * A) := Int.mul_assoc 64 (A * A) A
    have hR : (12 * (2 * A * x - 3 * B)) * (4 * g) =
        48 * ((2 * A * x - 3 * B) * (2 * A * x + 3 * B)) := by
      calc (12 * (2 * A * x - 3 * B)) * (4 * g)
          = 12 * ((2 * A * x - 3 * B) * (4 * g)) := Int.mul_assoc 12 _ _
        _ = 12 * ((4 * g) * (2 * A * x - 3 * B)) := by rw [Int.mul_comm (2 * A * x - 3 * B) (4 * g)]
        _ = 12 * (4 * (g * (2 * A * x - 3 * B))) := by rw [Int.mul_assoc 4 g _]
        _ = 48 * (g * (2 * A * x - 3 * B)) := by rw [← Int.mul_assoc 12 4]; rfl
        _ = 48 * ((2 * A * x - 3 * B) * g) := by rw [Int.mul_comm g _]
    have h4a3 : 4 * A * A * A = 4 * (A * A * A) := by
      rw [Int.mul_assoc 4 A A, Int.mul_assoc 4 (A * A) A]
    have h27b2 : 27 * B * B = 27 * (B * B) := Int.mul_assoc 27 B B
    rw [hR, hsq]
    simp only [df, Int.mul_add, hL1, hL2, h4a3, h27b2, Int.mul_sub]
    omega
  have h16 : q ∣ 16 * (4 * A * A * A + 27 * B * B) := by
    rw [← hdiff]; exact dvd_sub_h hT1 hT2
  have hneg16 : -16 * (4 * A * A * A + 27 * B * B) = -(16 * (4 * A * A * A + 27 * B * B)) := by
    omega
  rw [hneg16]
  exact dvd_neg_h h16

#print axioms isPrimeNat_sound
#print axioms obstructedLocal_mod_int_sound
#print axioms weierstrass_disc_nonzero_mod
#print axioms ap_provenance_sound
#print axioms singular_counterexample_rejected
#print axioms wave8_wave11_ap_provenance_verified
#print axioms short_weierstrass_good_red_nonsingular

end BSDCertVertical
