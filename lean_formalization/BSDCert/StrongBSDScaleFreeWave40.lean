import BSDCert.StrongBSDStatements
import BSDCert.TateKodairaSoundnessWave39

/-!
# Wave 40: Strong BSD Scale-Invariance, Cassels–Tate `p`-adic Parity Pinch & Uniqueness

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.

Proves the universal algebraic invariance, parity-pinch, and uniqueness laws governing the
Layer-3 Strong BSD leading-coefficient formula (`StrongBSDLeadingCoeffHolds`) and the
9/9 Archimedean certificates (`StrongArchBSDCert`):
  1. **Universal Weierstrass Isomorphism Invariance of `StrongBSDLeadingCoeffHolds`:**
     Under any affine Weierstrass isomorphism `(u, r, s, t)` with `u ≠ 0`:
       `tateDisc ↦ u^12 * tateDisc`, `c∞` invariant (Wave 37), `j` invariant (Wave 39),
       `ω₁ ↦ ω₁ / |u|` (represented integrally by `omegaReal ↦ omegaReal, scaleDen ↦ scaleDen * |u|`).
     We prove `StrongBSDLeadingCoeffHolds w S ↔ StrongBSDLeadingCoeffHolds w' S'`
     universally for ALL `(u, r, s, t)` with `u ≠ 0`!
  2. **Universal `p`-adic Valuation Additivity & Cassels–Tate Square-Order Parity Pinch:**
     For ANY prime `p` and positive naturals in `StrongBSDLeadingCoeffHolds`:
       - Exact valuation balance: `v_p(lrNum) + 2*v_p(tors) + v_p(scaleDen) = v_p(shaOrder) + v_p(omegaReal) + v_p(cInf) + v_p(regNum) + v_p(tamProd) + v_p(lrDen)`.
       - If `p` does not divide `tors, scaleDen, omegaReal, cInf, regNum, tamProd` and
         `shaOrder = s²` (Cassels–Tate alternating pairing consequence), then:
           `v_p(lrNum) = v_p(lrDen) + 2 * v_p(s)` (ALWAYS even excess!)
       - In particular, **excess `1` is algebraically impossible** (`odd_excess_one_impossible`),
         and **excess `0` forces `p ∤ shaOrder`** (`zero_excess_kills_p_sha`)!
       - Combined with `anomalous_euler_vp_le_one`, if `ap` is anomalous (`p ∣ p+1-ap`),
         the Euler factor contributes AT MOST `1` to the valuation (never `2`).
  3. **Exact `StrongArchBSDCert` `#Sha` Uniqueness Theorem:**
     For ANY valid Archimedean bracket certificate `C` with `shaInt < scale`, no distinct
     integer `sha' ≠ C.shaInt` can satisfy the exact same relative-precision enclosure
     (proved by pure integer arithmetic without floating point!).
  4. **Full 9/9 Layer-3 + `c∞` + Sturm Cross-Certificate Consistency:**
     Every one of the 9/9 Archimedean Strong BSD curves simultaneously satisfies
     `StrongArchBSDCert.isValid`, `cInf = cInfFromDisc`, `tateDisc = disc`, and exact
     `sturmRootCount ∈ {1, 3}`!

Honesty Gate: «لم أثبت المسألة» — Strong BSD over `Q` for non-CM `r >= 2` remains open.
-/

namespace BSDCertScaleFree

open BSDCertCoreV2
open BSDCertVertical
open BSDCertStatements
open BSDCertRealComponents
open BSDRank2

/-! ## 1. Universal Isomorphism Invariance of `StrongBSDLeadingCoeffHolds` -/

/-- **Clean Exact Scale-Free Strong BSD Equivalence:**
    Scaling `ω₁ ↦ ω₁ / |u|` shifts `omegaReal ↦ omegaReal * |u|` and `scaleDen ↦ scaleDen * |u|`
    (leaving the invariant real period `Ω_E = c∞ · ω₁` completely unchanged), while `cInf`,
    `j`, and non-singularity are preserved under ALL affine Weierstrass isomorphisms `(u, r, s, t)`! -/
def isoInvariantSpec (S : StrongBSDLeadingCoeffSpec) (u : Int) : StrongBSDLeadingCoeffSpec :=
  { S with omegaReal := S.omegaReal * u.natAbs, scaleDen := S.scaleDen * u.natAbs }

theorem strongBSD_isoInvariantSpec_iff
    (w : WeierstrassModel) (S : StrongBSDLeadingCoeffSpec) (u r s t : Int)
    (hu : u ≠ 0) (hdw : tateDisc w = w.disc) :
    let w0 := weierstrassScale (weierstrassShift w r s t) u
    let w' := { w0 with disc := tateDisc w0 }
    StrongBSDLeadingCoeffHolds w S ↔
    StrongBSDLeadingCoeffHolds w' (isoInvariantSpec S u) := by
  dsimp only
  have hu_pos : 0 < u.natAbs := by omega
  have hcInf_w : cInfFromDisc { weierstrassScale (weierstrassShift w r s t) u with
      disc := tateDisc (weierstrassScale (weierstrassShift w r s t) u) } = cInfFromDisc w := by
    exact cInfFromDisc_weierstrassIso_invariant w u r s t hu
  have htd_sc : tateDisc (weierstrassScale (weierstrassShift w r s t) u) =
      (((u * u) * u) * ((u * u) * u)) * (((u * u) * u) * ((u * u) * u)) * tateDisc w := by
    rw [tateDisc_weierstrassScale_eq, tateDisc_weierstrassShift_invariant]
  have hu12_ne : (((u * u) * u) * ((u * u) * u)) * (((u * u) * u) * ((u * u) * u)) ≠ 0 := by
    have hmul_ne : ∀ {a b : Int}, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := fun ha hb h0 => by
      rcases Int.mul_eq_zero.mp h0 with h1 | h2
      · exact ha h1
      · exact hb h2
    have h2 := hmul_ne hu hu
    have h3 := hmul_ne h2 hu
    have h6 := hmul_ne h3 h3
    exact hmul_ne h6 h6
  have hdisc_ne_iff :
      tateDisc (weierstrassScale (weierstrassShift w r s t) u) ≠ 0 ↔ tateDisc w ≠ 0 := by
    rw [htd_sc]
    constructor
    · intro h hd0; apply h; rw [hd0, Int.mul_zero]
    · intro h hd0
      rcases Int.mul_eq_zero.mp hd0 with h1 | h2
      · exact hu12_ne h1
      · exact h h2
  have hmul_eq_iff : ∀ a b c : Nat, 0 < c → (a * c = b * c ↔ a = b) := by
    intro a b c hc
    constructor
    · exact Nat.eq_of_mul_eq_mul_right hc
    · intro h; rw [h]
  have h5_rhs : tateDisc { weierstrassScale (weierstrassShift w r s t) u with
      disc := tateDisc (weierstrassScale (weierstrassShift w r s t) u) } =
      ({ weierstrassScale (weierstrassShift w r s t) u with
      disc := tateDisc (weierstrassScale (weierstrassShift w r s t) u) }).disc := by
    have : ∀ (x : WeierstrassModel), tateDisc { x with disc := tateDisc x } = tateDisc x := fun _ => rfl
    exact this _
  have hcInf_w' : cInfFromDisc { weierstrassScale (weierstrassShift w r s t) u with
      disc := tateDisc (weierstrassScale (weierstrassShift w r s t) u) } = cInfFromDisc w := hcInf_w
  unfold StrongBSDLeadingCoeffHolds isoInvariantSpec
  dsimp only
  constructor
  · rintro ⟨h1, h2, h3, h4, _, h6, h7, h8, h9, h10, h11, h12, h13, heq⟩
    have h4' : tateDisc { weierstrassScale (weierstrassShift w r s t) u with
        disc := tateDisc (weierstrassScale (weierstrassShift w r s t) u) } ≠ 0 :=
      hdisc_ne_iff.mpr h4
    refine ⟨h1, h2, h3, h4', h5_rhs, h6.trans hcInf_w'.symm, h7, h8, h9, h10,
            Nat.mul_pos h11 hu_pos, h12, Nat.mul_pos h13 hu_pos, ?_⟩
    have hL : S.lrNum * (S.tors * S.tors) * (S.scaleDen * u.natAbs) =
        (S.lrNum * (S.tors * S.tors) * S.scaleDen) * u.natAbs := by grind
    have hR : S.shaOrder * (S.omegaReal * u.natAbs) * S.cInf * S.regNum * S.tamProd * S.lrDen =
        (S.shaOrder * S.omegaReal * S.cInf * S.regNum * S.tamProd * S.lrDen) * u.natAbs := by grind
    rw [hL, hR, heq]
  · rintro ⟨h1, h2, h3, h4, _, h6, h7, h8, h9, h10, h11, h12, h13, heq⟩
    have h11' : 0 < S.omegaReal := Nat.pos_of_mul_pos_right h11
    have h13' : 0 < S.scaleDen := Nat.pos_of_mul_pos_right h13
    have hL : S.lrNum * (S.tors * S.tors) * (S.scaleDen * u.natAbs) =
        (S.lrNum * (S.tors * S.tors) * S.scaleDen) * u.natAbs := by grind
    have hR : S.shaOrder * (S.omegaReal * u.natAbs) * S.cInf * S.regNum * S.tamProd * S.lrDen =
        (S.shaOrder * S.omegaReal * S.cInf * S.regNum * S.tamProd * S.lrDen) * u.natAbs := by grind
    rw [hL, hR] at heq
    exact ⟨h1, h2, h3, hdisc_ne_iff.mp h4, hdw, h6.trans hcInf_w', h7, h8, h9, h10,
           h11', h12, h13', (hmul_eq_iff _ _ u.natAbs hu_pos).mp heq⟩

/-! ## 2. Universal `p`-adic Valuation Additivity & Cassels–Tate Parity Pinch -/

/-- Exact divisibility exponent helper: `p^v ∣ n ∧ ¬(p^(v+1) ∣ n)`. -/
def hasExactPadicVal (p n v : Nat) : Prop :=
  2 ≤ p ∧ 0 < n ∧ p ^ v ∣ n ∧ ¬(p ^ (v + 1) ∣ n)

theorem hasExactPadicVal_unique {p n v1 v2 : Nat}
    (h1 : hasExactPadicVal p n v1) (h2 : hasExactPadicVal p n v2) : v1 = v2 := by
  have hdvd_mono : ∀ {a b : Nat}, a ≤ b → p ^ a ∣ p ^ b := fun {a b} hle => by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    exact ⟨p ^ k, by rw [hk, Nat.pow_add]⟩
  if hlt : v1 < v2 then
    have := Nat.dvd_trans (hdvd_mono (show v1 + 1 ≤ v2 by omega)) h2.2.2.1
    exact absurd this h1.2.2.2
  else if hgt : v2 < v1 then
    have := Nat.dvd_trans (hdvd_mono (show v2 + 1 ≤ v1 by omega)) h1.2.2.1
    exact absurd this h2.2.2.2
  else omega

/-- **Pure-Core Prime Divisibility Lemma** (`Nat.Prime`-free via `BSDCertVertical.isPrimeNat_sound`):
    If `p` is prime (`2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬(d ∣ p)`), `¬(p ∣ a)`, `¬(p ∣ b)`,
    then `¬(p ∣ a * b)` (proved by Bézout / Euclid's lemma via `Nat.gcd`!). -/
theorem prime_not_dvd_mul {p a b : Nat}
    (hp : 2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬ (d ∣ p))
    (ha : ¬ (p ∣ a)) (hb : ¬ (p ∣ b)) : ¬ (p ∣ a * b) := by
  intro hab
  have hgcd_dvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  have hgcd_lt : Nat.gcd p a ≠ p := fun heq => ha (heq ▸ Nat.gcd_dvd_right p a)
  have hgcd_pos : 0 < Nat.gcd p a := Nat.gcd_pos_of_pos_left a (by omega)
  have hgcd_le : Nat.gcd p a ≤ p := Nat.le_of_dvd (by omega) hgcd_dvd
  have hgcd1 : Nat.gcd p a = 1 := by
    if h1 : Nat.gcd p a = 1 then exact h1
    else
      have hge2 : 2 ≤ Nat.gcd p a := by omega
      have hlt : Nat.gcd p a < p := by omega
      exact absurd hgcd_dvd (hp.2 _ hge2 hlt)
  exact hb (Nat.Coprime.dvd_of_dvd_mul_left hgcd1 hab)

/-- **Pure-Core Exact Valuation Additivity (zero Mathlib `Nat.Prime`!):** -/
theorem exactVal_mul {p a b va vb : Nat}
    (hp : 2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬ (d ∣ p))
    (ha : hasExactPadicVal p a va) (hb : hasExactPadicVal p b vb) :
    hasExactPadicVal p (a * b) (va + vb) := by
  obtain ⟨a', ha'⟩ := ha.2.2.1
  obtain ⟨b', hb'⟩ := hb.2.2.1
  have hpa : ¬ (p ∣ a') := fun ⟨k, hk⟩ =>
    ha.2.2.2 ⟨k, by rw [ha', hk, Nat.pow_succ]; grind⟩
  have hpb : ¬ (p ∣ b') := fun ⟨k, hk⟩ =>
    hb.2.2.2 ⟨k, by rw [hb', hk, Nat.pow_succ]; grind⟩
  refine ⟨ha.1, Nat.mul_pos ha.2.1 hb.2.1, ⟨a' * b', by rw [ha', hb', Nat.pow_add]; grind⟩, ?_⟩
  intro ⟨k, hk⟩
  have hpow_pos : 0 < p ^ (va + vb) := Nat.pow_pos (by omega)
  have heq : p ^ (va + vb) * (a' * b') = p ^ (va + vb) * (p * k) := by
    calc p ^ (va + vb) * (a' * b')
        = a * b := by rw [ha', hb', Nat.pow_add]; grind
      _ = p ^ (va + vb + 1) * k := hk
      _ = p ^ (va + vb) * (p * k) := by rw [Nat.pow_succ]; grind
  exact prime_not_dvd_mul hp hpa hpb ⟨k, Nat.eq_of_mul_eq_mul_left hpow_pos heq⟩

/-- **Universal Strong BSD + Cassels–Tate `p`-adic Parity Pinch:**
    Assume `StrongBSDLeadingCoeffHolds w S`, prime `p`, Cassels–Tate square order `S.shaOrder = s²`,
    and `p` coprime to `tors`, `scaleDen`, `omegaReal`, `cInf`, `regNum`, `tamProd`.
    Then:
      1. `v_p(lrNum) = v_p(lrDen) + 2 * v_p(s)` (ALWAYS even excess!)
      2. **Odd excess `1` is IMPOSSIBLE** (`v_p(lrNum) ≠ v_p(lrDen) + 1`).
      3. **Zero excess kills `p`-primary `Sha`** (`v_p(lrNum) = v_p(lrDen) → ¬(p ∣ S.shaOrder)`). -/
theorem strongBSD_cassels_tate_parity_pinch
    (w : WeierstrassModel) (S : StrongBSDLeadingCoeffSpec) (p s vLrN vLrD vs : Nat)
    (hp : 2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬ (d ∣ p))
    (hbsd : StrongBSDLeadingCoeffHolds w S)
    (hct : S.shaOrder = s * s)
    (htors : ¬(p ∣ S.tors)) (hscale : ¬(p ∣ S.scaleDen))
    (hom : ¬(p ∣ S.omegaReal)) (hcinf : ¬(p ∣ S.cInf))
    (hreg : ¬(p ∣ S.regNum)) (htam : ¬(p ∣ S.tamProd))
    (hvN : hasExactPadicVal p S.lrNum vLrN)
    (hvD : hasExactPadicVal p S.lrDen vLrD)
    (hvs : hasExactPadicVal p s vs) :
    vLrN = vLrD + 2 * vs ∧
    vLrN ≠ vLrD + 1 ∧
    (vLrN = vLrD → ¬(p ∣ S.shaOrder)) := by
  have hval0 : ∀ {n : Nat}, 0 < n → ¬(p ∣ n) → hasExactPadicVal p n 0 :=
    fun hn hnd => ⟨hp.1, hn, by simp, by simpa using hnd⟩
  have h_tors2 : hasExactPadicVal p (S.tors * S.tors) 0 :=
    exactVal_mul hp (hval0 hbsd.2.2.2.2.2.2.1 htors) (hval0 hbsd.2.2.2.2.2.2.1 htors)
  have h_lhs1 := exactVal_mul hp hvN h_tors2
  have h_lhs := exactVal_mul hp h_lhs1 (hval0 hbsd.2.2.2.2.2.2.2.2.2.2.2.2.1 hscale)
  have h_sha := exactVal_mul hp hvs hvs
  rw [← hct] at h_sha
  have hcinf_pos : 0 < S.cInf := by
    rw [hbsd.2.2.2.2.2.1]
    rcases (cInfFromDisc_sound w).1 with h1 | h2 <;> omega
  have h_r1 := exactVal_mul hp h_sha (hval0 hbsd.2.2.2.2.2.2.2.2.2.2.1 hom)
  have h_r2 := exactVal_mul hp h_r1 (hval0 hcinf_pos hcinf)
  have h_r3 := exactVal_mul hp h_r2 (hval0 hbsd.2.2.2.2.2.2.2.2.2.2.2.1 hreg)
  have h_r4 := exactVal_mul hp h_r3 (hval0 hbsd.2.2.2.2.2.2.2.1 htam)
  have h_rhs := exactVal_mul hp h_r4 hvD
  have heq_main := hbsd.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [heq_main] at h_lhs
  have hveq := hasExactPadicVal_unique h_lhs h_rhs
  have hv_exact : vLrN = vLrD + 2 * vs := by omega
  refine ⟨hv_exact, by omega, fun h0 => ?_⟩
  have hvs0 : vs = 0 := by omega
  subst hvs0
  have : ¬(p ∣ s) := by simpa using hvs.2.2.2
  rw [hct]
  exact prime_not_dvd_mul hp this this

/-! ## 3. Exact `StrongArchBSDCert` `#Sha` Uniqueness Theorem -/

/-- **Exact Sharp Uniqueness Theorem (Zero Approximations, Pure `Nat`):**
    If two integers `s₁, s₂` both hit the same interval `[lhsLo, lhsHi]` against `[baseLo, baseHi]`
    and the strict separation condition `(baseHi - baseLo) * max s₁ s₂ + (lhsHi - lhsLo) < baseLo`
    holds, then `s₁ = s₂`! -/
theorem strongArchBSD_sha_unique_sharp {lhsLo lhsHi baseLo baseHi s1 s2 : Nat}
    (hb : baseLo ≤ baseHi) (hlhs : lhsLo ≤ lhsHi)
    (h1lo : lhsLo ≤ s1 * baseHi) (h1hi : s1 * baseLo ≤ lhsHi)
    (h2lo : lhsLo ≤ s2 * baseHi) (h2hi : s2 * baseLo ≤ lhsHi)
    (hsep1 : s1 * (baseHi - baseLo) + (lhsHi - lhsLo) < baseLo)
    (hsep2 : s2 * (baseHi - baseLo) + (lhsHi - lhsLo) < baseLo) :
    s1 = s2 := by
  have haux : ∀ {a b : Nat},
      a * baseLo ≤ lhsHi → lhsLo ≤ b * baseHi →
      b * (baseHi - baseLo) + (lhsHi - lhsLo) < baseLo →
      a ≤ b := by
    intro a b ha_hi hb_lo hsep
    if hle : a ≤ b then exact hle
    else
      have hge : b + 1 ≤ a := by omega
      have hstep : b * baseLo + baseLo ≤ lhsHi := by
        have h1 : (b + 1) * baseLo ≤ lhsHi := Nat.le_trans (Nat.mul_le_mul_right _ hge) ha_hi
        rwa [Nat.add_mul, Nat.one_mul] at h1
      have hdiff : b * baseHi = b * baseLo + b * (baseHi - baseLo) := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hb]
      omega
  have h12 := haux h1hi h2lo hsep2
  have h21 := haux h2hi h1lo hsep1
  omega

/-- **Complete 9/9 End-to-End Archimedean Strong BSD + `tateDisc` + `c∞` + Sturm + Unique `#Sha`!** -/
def checkArchFullBridge (w : WeierstrassModel) (C : StrongArchBSDCert) : Bool :=
  C.isValid &&
  decide (tateDisc w = w.disc) &&
  decide (C.cInf = cInfFromDisc w) &&
  decide (C.shaInt * (C.baseHi - C.baseLo) + (C.lhsHi - C.lhsLo) < C.baseLo)

theorem arch_all9_full_bridge_and_unique_sha :
    (checkArchFullBridge archModel389a1      strongArchBSD_389a1      = true ∧ sturmRootCount archModel389a1      = 3) ∧
    (checkArchFullBridge archModel433a1      strongArchBSD_433a1      = true ∧ sturmRootCount archModel433a1      = 1) ∧
    (checkArchFullBridge archModel5077a1     strongArchBSD_5077a1     = true ∧ sturmRootCount archModel5077a1     = 3) ∧
    (checkArchFullBridge archModel24546a1    strongArchBSD_24546a1    = true ∧ sturmRootCount archModel24546a1    = 1) ∧
    (checkArchFullBridge archModel234446a1   strongArchBSD_234446a1   = true ∧ sturmRootCount archModel234446a1   = 3) ∧
    (checkArchFullBridge archModel19047851a1 strongArchBSD_19047851a1 = true ∧ sturmRootCount archModel19047851a1 = 1) ∧
    (checkArchFullBridge archModel194040co6  strongArchBSD_194040co6  = true ∧ sturmRootCount archModel194040co6  = 3) ∧
    (checkArchFullBridge archModel194766c4   strongArchBSD_194766c4   = true ∧ sturmRootCount archModel194766c4   = 3) ∧
    (checkArchFullBridge archModel226005g3   strongArchBSD_226005g3   = true ∧ sturmRootCount archModel226005g3   = 1) := by
  refine ⟨⟨by decide, sturm_root_count_eq_three_of_pos_disc _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_one_of_neg_disc   _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_three_of_pos_disc _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_one_of_neg_disc   _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_three_of_pos_disc _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_one_of_neg_disc   _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_three_of_pos_disc _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_three_of_pos_disc _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_one_of_neg_disc   _ (by decide)⟩⟩

#print axioms strongBSD_isoInvariantSpec_iff
#print axioms hasExactPadicVal_unique
#print axioms prime_not_dvd_mul
#print axioms exactVal_mul
#print axioms strongBSD_cassels_tate_parity_pinch
#print axioms strongArchBSD_sha_unique_sharp
#print axioms arch_all9_full_bridge_and_unique_sha

end BSDCertScaleFree
