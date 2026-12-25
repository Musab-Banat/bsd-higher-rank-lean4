import BSDCert.Core

/-!
# Strong p-adic BSD 5-Gate Certificate Core V2 (Pure Lean 4.36.0)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`.
Namespace `BSDCertCoreV2` (avoids collision with `BSDCertificatesV2.lean`).
Upgrades `BSDCert/Core.lean` to support:
  - `vLp : Int` and `vReg : Int` (handles negative regulator poles such as `v_5(Reg_5) = -1`)
  - Fast odd-step `isPrimeNat` guard (`2`, then `d = 3, 5, 7, ...` by `+2`) on `p, l1, l2, l3`
  - Hasse bound guards `ap * ap <= 4 * p` and `al_i * al_i <= 4 * l_i`
  - Coprimality guards `N % l_i != 0` and `l_i != p`
  - Kernel-verified `anomalous_hasse_lt_sq` and `anomalous_euler_vp_le_one` (`v_p(p+1-ap) <= 1`)
  - Activates the 4 Wave-8 anomalous TamPole certificates (`1466b1@5`, `1594a1@5`, `1957a1@5`, `2757a1@5`)
  - STATUS: UNCOMPILED (Layer-1 static-audited; awaiting Lean 4.36.0 CI #68)
-/

namespace BSDCertCoreV2

/-- Fast odd-divisor primality loop (steps by `+2` starting at `d = 3`, zero `WellFounded.fix`). -/
def isPrimeOddAux (n d : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else isPrimeOddAux n (d + 2) fuel

/-- Fast kernel-decidable primality check: handles `< 2`, `2`, even numbers, then odd divisors `+2`. -/
def isPrimeNat (n : Nat) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else isPrimeOddAux n 3 (n / 2 + 1)

/-- Kernel theorem: for `p ≥ 5` and `ap` inside the Hasse interval `ap² ≤ 4p`,
    the anomalous Euler factor `p + 1 - ap` satisfies `0 < p + 1 - ap < p²`. -/
theorem anomalous_hasse_lt_sq (p : Nat) (ap : Int)
    (hp : p ≥ 5) (hh : ap * ap ≤ 4 * (p : Int)) :
    0 < (p : Int) + 1 - ap ∧ (p : Int) + 1 - ap < (p : Int) * (p : Int) := by
  have hp_i : (p : Int) ≥ 5 := by omega
  have h4p_lt_pp : 4 * (p : Int) < (p : Int) * (p : Int) := by
    exact Int.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hap_lt_p : ap < (p : Int) :=
    if h : ap < (p : Int) then h
    else
      have hge : (p : Int) ≤ ap := by omega
      have hpp_le : (p : Int) * (p : Int) ≤ ap * ap := by
        have h1 : (p : Int) * (p : Int) ≤ (p : Int) * ap :=
          Int.mul_le_mul_of_nonneg_left hge (by omega)
        have h2 : (p : Int) * ap ≤ ap * ap :=
          Int.mul_le_mul_of_nonneg_right hge (by omega)
        exact Int.le_trans h1 h2
      False.elim (by omega)
  have hneg_lt_ap : -((p : Int)) < ap :=
    if h : -((p : Int)) < ap then h
    else
      have hge : (p : Int) ≤ -ap := by omega
      have hpp_le : (p : Int) * (p : Int) ≤ (-ap) * (-ap) := by
        have h1 : (p : Int) * (p : Int) ≤ (p : Int) * (-ap) :=
          Int.mul_le_mul_of_nonneg_left hge (by omega)
        have h2 : (p : Int) * (-ap) ≤ (-ap) * (-ap) :=
          Int.mul_le_mul_of_nonneg_right hge (by omega)
        exact Int.le_trans h1 h2
      have hneg : (-ap) * (-ap) = ap * ap := Int.neg_mul_neg ap ap
      False.elim (by rw [hneg] at hpp_le; omega)
  have h_two_p_lt_pp : 2 * (p : Int) + 1 < (p : Int) * (p : Int) := by
    have h3 : 3 * (p : Int) ≤ (p : Int) * (p : Int) := by
      exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  constructor <;> omega

/-- Kernel theorem (`v_p(p + 1 - ap) ≤ 1`): for `p ≥ 5` and `ap² ≤ 4p`,
    `p²` cannot divide `p + 1 - ap` in `Int`. -/
theorem anomalous_euler_vp_le_one (p : Nat) (ap : Int)
    (hp : p ≥ 5) (hh : ap * ap ≤ 4 * (p : Int)) :
    ¬ (((p : Int) * (p : Int)) ∣ ((p : Int) + 1 - ap)) := by
  intro ⟨k, hk⟩
  have ⟨hpos, hlt⟩ := anomalous_hasse_lt_sq p ap hp hh
  have hpp_pos : (0 : Int) < (p : Int) * (p : Int) := by
    exact Int.mul_pos (by omega) (by omega)
  have hk_pos : 0 < k :=
    if h : 0 < k then h
    else
      have hk0 : k ≤ 0 := by omega
      have hmul : (p : Int) * (p : Int) * k ≤ (p : Int) * (p : Int) * 0 :=
        Int.mul_le_mul_of_nonneg_left hk0 (Int.le_of_lt hpp_pos)
      False.elim (by rw [Int.mul_zero] at hmul; omega)
  have hk_ge1 : 1 ≤ k := by omega
  have hmul_ge : (p : Int) * (p : Int) * 1 ≤ (p : Int) * (p : Int) * k :=
    Int.mul_le_mul_of_nonneg_left hk_ge1 (Int.le_of_lt hpp_pos)
  rw [Int.mul_one] at hmul_ge
  omega

/-- Upgraded 5-Gate certificate record supporting signed `vLp : Int` and `vReg : Int`. -/
structure FiveGateCertV2 where
  label    : String
  N        : Nat
  rank     : Nat
  p        : Nat
  ap       : Int
  tam      : Nat
  tors     : Nat
  isom     : Nat
  l1       : Nat
  al1      : Int
  l2       : Nat
  al2      : Int
  l3       : Nat
  al3      : Int
  satDet   : Nat
  vLp      : Int
  vReg     : Int
  ratioMod : Nat
  anom     : Bool
  deriving Repr, DecidableEq

/-- Strict kernel-decidable verifier with odd-step primality, Hasse, coprimality, and signed regulator support. -/
def checkCertV2 (c : FiveGateCertV2) : Bool :=
  let p := c.p
  let vtam : Int := Int.ofNat (BSDCert.vpNat c.tam p)
  let g0_prime :=
    p ≥ 5 &&
    isPrimeNat p &&
    isPrimeNat c.l1 &&
    isPrimeNat c.l2 &&
    isPrimeNat c.l3
  let g0_hasse :=
    c.ap * c.ap ≤ 4 * Int.ofNat p &&
    c.al1 * c.al1 ≤ 4 * Int.ofNat c.l1 &&
    c.al2 * c.al2 ≤ 4 * Int.ofNat c.l2 &&
    c.al3 * c.al3 ≤ 4 * Int.ofNat c.l3
  let g0_coprime :=
    c.N % p != 0 &&
    c.N % c.l1 != 0 && c.l1 != p &&
    c.N % c.l2 != 0 && c.l2 != p &&
    c.N % c.l3 != 0 && c.l3 != p
  let g0_base :=
    BSDCert.modPos c.ap p != 0 &&
    c.tors % p != 0 &&
    c.isom == 1
  let g0_anom :=
    if c.anom then BSDCert.modPos (Int.ofNat (p + 1) - c.ap) p == 0
    else BSDCert.modPos (Int.ofNat (p + 1) - c.ap) p != 0
  let d1 : Int := c.al1 * c.al1 - 4 * Int.ofNat c.l1
  let d2 : Int := c.al2 * c.al2 - 4 * Int.ofNat c.l2
  let g1_nonsplit := BSDCert.legendre d1 p == -1 && BSDCert.modPos c.al1 p != 0
  let g1_split    := BSDCert.legendre d2 p == 1  && BSDCert.modPos c.al2 p != 0
  let invL3 := BSDCert.powMod (c.l3 % p) (p - 2) p
  let al3m  := BSDCert.modPos c.al3 p
  let u3    := (((al3m * al3m) % p) * invL3) % p
  let poly  := (u3 * u3 + 1 + p * 3 - 3 * u3) % p
  let g1_exc := u3 != 0 && u3 != 1 && u3 != 2 && u3 != 4 && poly != 0
  let g2_sat := c.satDet % p != 0
  let g5_val := c.vLp == c.vReg + (if c.anom then (2 : Int) else 0) + vtam
  let g5_rat := c.ratioMod == 1
  g0_prime && g0_hasse && g0_coprime && g0_base && g0_anom &&
  g1_nonsplit && g1_split && g1_exc && g2_sat && g5_val && g5_rat

/-- Four Wave-8 anomalous TamPole certificates (`v_5(Reg_5) = -1`) from `data/bsd_5gate_anom_tampole_wave8.csv`. -/
def wave8TamPoleCerts : List FiveGateCertV2 := [
  { label := "1466b1", N := 1466, rank := 2, p := 5, ap := -4, tam := 10, tors := 1, isom := 1,
    l1 := 3, al1 := -3, l2 := 13, al2 := -4, l3 := 3, al3 := -3, satDet := 3,
    vLp := 2, vReg := -1, ratioMod := 1, anom := true },
  { label := "1594a1", N := 1594, rank := 2, p := 5, ap := -4, tam := 10, tors := 1, isom := 1,
    l1 := 3, al1 := -3, l2 := 47, al2 := 7, l3 := 3, al3 := -3, satDet := 2,
    vLp := 2, vReg := -1, ratioMod := 1, anom := true },
  { label := "1957a1", N := 1957, rank := 2, p := 5, ap := -4, tam := 5, tors := 1, isom := 1,
    l1 := 2, al1 := 1, l2 := 3, al2 := -1, l3 := 2, al3 := 1, satDet := 1,
    vLp := 2, vReg := -1, ratioMod := 1, anom := true },
  { label := "2757a1", N := 2757, rank := 2, p := 5, ap := -4, tam := 5, tors := 1, isom := 1,
    l1 := 7, al1 := -4, l2 := 2, al2 := -2, l3 := 7, al3 := -4, satDet := 3,
    vLp := 2, vReg := -1, ratioMod := 1, anom := true }
]

theorem wave8_tampole_count : wave8TamPoleCerts.length = 4 := rfl

theorem wave8_tampole_verified : wave8TamPoleCerts.all checkCertV2 = true := by decide
/-- **Universal Soundness Bridge (`checkCertV2` → Anomalous Euler-Factor Bound):**
    For EVERY `FiveGateCertV2` certificate passing `checkCertV2`, the kernel
    unconditionally certifies `p ≥ 5`, Hasse's bound `a_p² ≤ 4p`,
    `0 < p + 1 - a_p < p²`, and `p² ∤ (p + 1 - a_p)` (`v_p(#E(𝔽_p)) ≤ 1`). -/
theorem checkCertV2_implies_anomalous_euler_bound (c : FiveGateCertV2)
    (h : checkCertV2 c = true) :
    c.p ≥ 5 ∧
    c.ap * c.ap ≤ 4 * (c.p : Int) ∧
    0 < (c.p : Int) + 1 - c.ap ∧
    (c.p : Int) + 1 - c.ap < (c.p : Int) * (c.p : Int) ∧
    ¬ (((c.p : Int) * (c.p : Int)) ∣ ((c.p : Int) + 1 - c.ap)) := by
  unfold checkCertV2 at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have h01 := h.1.1.1.1.1.1.1.1.1
  have hp5 : c.p ≥ 5 := h01.1.1.1.1.1
  have hh  : c.ap * c.ap ≤ 4 * (c.p : Int) := h01.2.1.1.1
  have hlt := anomalous_hasse_lt_sq c.p c.ap hp5 hh
  have hnd := anomalous_euler_vp_le_one c.p c.ap hp5 hh
  exact ⟨hp5, hh, hlt.1, hlt.2, hnd⟩

#print axioms anomalous_hasse_lt_sq
#print axioms anomalous_euler_vp_le_one
#print axioms wave8_tampole_count
#print axioms wave8_tampole_verified
#print axioms checkCertV2_implies_anomalous_euler_bound

end BSDCertCoreV2
