import BSDCert.CoreV2
import BSDCert.VerticalSoundness

/-!
# Layer-3 Separated Target Statements for Strong BSD (Pure Lean 4.36.0)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Following the Layer-3 Formal Statement Review gate (`2026-12-24`):
  1. Separates target Strong BSD specifications and anti-vacuity guards from proof batches.
  2. Explicitly distinguishes **Strong BSD** (leading coefficient formula, `Sha[p^∞]`,
     non-CM `r ≥ 2` over `ℚ`) from **Weak BSD** (rank equality only, `ord_{s=1} L(E,s) = r`).
  3. Explicitly requires `cInf` (`1` or `2`) to appear in the leading-coefficient relation
     (closing the unused-field observation from our Layer-3 audit of `StrongArchimedeanBSDCAP.lean`).
  4. Ties `CertV2` directly to `WeierstrassModel` provenance (`isPrimeNat_sound` +
     `disc ≢ 0 (mod q)` + `apFromWeierstrass`) for all three primes `p`, `l1`, `l2`.

Honesty Gate: «لم أثبت المسألة» — Strong BSD over `ℚ` for non-CM `r ≥ 2` remains open.
STATUS: UNCOMPILED (Layer-1 + Layer-3 audited; awaiting Wave-19 CI)
-/

namespace BSDCertStatements

open BSDCertCoreV2
open BSDCertVertical

/-- Explicit mathematical signature separating **Strong BSD** (leading coefficient formula)
    from Weak BSD (which asserts only `ord_{s=1} L(E,s) = r` and leaves `shaOrder`
    and the leading coefficient undetermined).
    All quantities are exact rational-scaled positive integers:
      `lrNum * tors^2 * scaleDen = shaOrder * omegaReal * cInf * regNum * tamProd * lrDen`. -/
structure StrongBSDLeadingCoeffSpec where
  label      : String
  conductor  : Nat
  rank       : Nat
  isNonCM    : Bool
  cInf       : Nat
  tors       : Nat
  tamProd    : Nat
  shaOrder   : Nat
  lrNum      : Nat
  lrDen      : Nat
  omegaReal  : Nat
  regNum     : Nat
  scaleDen   : Nat
  deriving Repr, DecidableEq

/-- Non-degenerate Strong BSD target predicate for non-CM higher-rank (`r ≥ 2`) curves:
    explicitly binds `cInf ∈ {1, 2}` into the leading-coefficient identity and enforces
    strict positivity of every factor so the statement cannot hold vacuously. -/
def StrongBSDLeadingCoeffHolds (S : StrongBSDLeadingCoeffSpec) : Prop :=
  S.isNonCM = true ∧
  2 ≤ S.rank ∧
  0 < S.conductor ∧
  (S.cInf = 1 ∨ S.cInf = 2) ∧
  0 < S.tors ∧
  0 < S.tamProd ∧
  0 < S.shaOrder ∧
  0 < S.lrDen ∧
  0 < S.omegaReal ∧
  0 < S.regNum ∧
  0 < S.scaleDen ∧
  S.lrNum * (S.tors * S.tors) * S.scaleDen =
    S.shaOrder * S.omegaReal * S.cInf * S.regNum * S.tamProd * S.lrDen

/-- Full vertical provenance specification tying a `CertV2` certificate directly to its
    minimal `WeierstrassModel`: enforces all 5 gates in `checkCertV2` AND verifies
    primality, good reduction (`disc ≢ 0 mod q`), and exact Frobenius trace from the
    Weierstrass equation for all three primes `p`, `l1`, `l2`. -/
def CertV2ProvenanceValid (w : WeierstrassModel) (c : FiveGateCertV2) : Prop :=
  checkCertV2 c = true ∧
  checkApProvenance w c.p c.ap = true ∧
  checkApProvenance w c.l1 c.al1 = true ∧
  checkApProvenance w c.l2 c.al2 = true

/-- **Layer-3 Soundness Bridge:** Any certificate satisfying `CertV2ProvenanceValid w c`
    automatically has genuinely prime `p`, `l1`, `l2` (via `isPrimeNat_sound`),
    good reduction (`disc ≢ 0 mod q`) at all three primes, and kernel-certified
    Frobenius traces `ap`, `al1`, `al2` computed directly from `w`. -/
theorem certV2_provenance_implies_prime_good_red (w : WeierstrassModel) (c : FiveGateCertV2)
    (h : CertV2ProvenanceValid w c) :
    (2 ≤ c.p ∧ ∀ d, 2 ≤ d → d < c.p → ¬ (d ∣ c.p)) ∧
    (2 ≤ c.l1 ∧ ∀ d, 2 ≤ d → d < c.l1 → ¬ (d ∣ c.l1)) ∧
    (2 ≤ c.l2 ∧ ∀ d, 2 ≤ d → d < c.l2 → ¬ (d ∣ c.l2)) ∧
    ((w.disc % (c.p : Int) + (c.p : Int)) % (c.p : Int) ≠ 0) ∧
    ((w.disc % (c.l1 : Int) + (c.l1 : Int)) % (c.l1 : Int) ≠ 0) ∧
    ((w.disc % (c.l2 : Int) + (c.l2 : Int)) % (c.l2 : Int) ≠ 0) ∧
    apFromWeierstrass w c.p = c.ap ∧
    apFromWeierstrass w c.l1 = c.al1 ∧
    apFromWeierstrass w c.l2 = c.al2 := by
  rcases h with ⟨_, hp, hl1, hl2⟩
  have hdp := weierstrass_disc_nonzero_mod w c.p c.ap hp
  have hdl1 := weierstrass_disc_nonzero_mod w c.l1 c.al1 hl1
  have hdl2 := weierstrass_disc_nonzero_mod w c.l2 c.al2 hl2
  have hap := ap_provenance_sound w c.p c.ap hp
  have hal1 := ap_provenance_sound w c.l1 c.al1 hl1
  have hal2 := ap_provenance_sound w c.l2 c.al2 hl2
  exact ⟨isPrimeNat_sound c.p hdp.1,
         isPrimeNat_sound c.l1 hdl1.1,
         isPrimeNat_sound c.l2 hdl2.1,
         hdp.2, hdl1.2, hdl2.2,
         hap.2, hal1.2, hal2.2⟩

/-- **Layer-3 Anti-Vacuity Negative Guard:** Pairing any certificate having `p = 5`
    with the singular cuspidal model `y² = x³` (`disc = 0`) is provably rejected. -/
theorem strong_bsd_provenance_rejects_singular (c : FiveGateCertV2) (hp5 : c.p = 5) (hap0 : c.ap = 0) :
    ¬ CertV2ProvenanceValid singularCuspidal c := by
  intro h
  have hcheck := h.2.1
  rw [hp5, hap0] at hcheck
  have hrej := singular_counterexample_rejected.2
  rw [hrej] at hcheck
  cases hcheck

/-- **Layer-3 Anti-Vacuity Positive Guard:** Witness that `CertV2ProvenanceValid`
    is non-vacuously satisfiable on a genuine non-CM rank-2 curve (`446d1@17`). -/
def witness446d1_p17 : FiveGateCertV2 :=
  { label := "446d1", N := 446, rank := 2, p := 17, ap := 1, tam := 2, tors := 1, isom := 1,
    l1 := 3, al1 := -3, l2 := 5, al2 := -4, l3 := 3, al3 := -3,
    satDet := 10, vLp := 2, vReg := 0, ratioMod := 1, anom := true }

theorem strong_bsd_provenance_non_vacuous :
    CertV2ProvenanceValid m446d1 witness446d1_p17 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

#print axioms certV2_provenance_implies_prime_good_red
#print axioms strong_bsd_provenance_rejects_singular
#print axioms strong_bsd_provenance_non_vacuous

end BSDCertStatements
