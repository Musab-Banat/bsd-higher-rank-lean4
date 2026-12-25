import BSDCert.CoreV2
import BSDCert.VerticalSoundness
import BSDRank2.StrongArchimedeanBSDCAP

/-!
# Layer-3 Separated Target Statements for Strong BSD (Pure Lean 4.36.0)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Following the Layer-3 Formal Statement Review gate (`2026-12-24`) and Red-Team audit
of `CI #118` (`main@a8a36b0`):
  1. Separates target Strong BSD specifications and anti-vacuity guards from proof batches.
  2. Explicitly computes Tate's discriminant `tateDisc w` from `(a1, a2, a3, a4, a6)`
     instead of trusting `w.disc` manually, and binds `cInf = cInfFromDisc w`
     (`c∞ = 2 ↔ tateDisc w > 0`).
  3. Upgrades `CertV2ProvenanceValid` to verify ALL FOUR primes `(p, l1, l2, l3)` and
     `(ap, al1, al2, al3)` required by Gate 2 (closing the `l3/al3` omission).
  4. Bridges `cInfFromDisc` directly to all **9/9** Archimedean Strong BSD certificates
     (`r = 2, 3, 4, 5`; `#Sha ∈ {1, 4}`) in `BSDRank2.StrongArchimedeanBSDCAP`.
  5. Rejects unanchored dummy specs and singular models (`y² = x³ mod 5`).

Honesty Gate: «لم أثبت المسألة» — Strong BSD over `ℚ` for non-CM `r ≥ 2` remains open.
STATUS: CI-VERIFIED (Wave 32: universal general-Weierstrass non-singularity bridged to tateDisc)
-/

namespace BSDCertStatements

open BSDCertCoreV2
open BSDCertVertical

/-- Exact Tate discriminant `Δ(E)` computed directly from Weierstrass coefficients
    `(a1, a2, a3, a4, a6)` over `ℤ` (never trusting `w.disc` manually). -/
def tateDisc (w : WeierstrassModel) : Int :=
  let b2 := w.a1 * w.a1 + 4 * w.a2
  let b4 := 2 * w.a4 + w.a1 * w.a3
  let b6 := w.a3 * w.a3 + 4 * w.a6
  let b8 := w.a1 * w.a1 * w.a6 + 4 * w.a2 * w.a6 - w.a1 * w.a3 * w.a4 +
            w.a2 * w.a3 * w.a3 - w.a4 * w.a4
  9 * b2 * b4 * b6 - b2 * b2 * b8 - 8 * b4 * b4 * b4 - 27 * b6 * b6

/-- Number of real connected components `c∞ ∈ {1, 2}` derived strictly from the sign
    of Tate's discriminant: `c∞ = 2 ↔ Δ(E) > 0`. -/
def cInfFromDisc (w : WeierstrassModel) : Nat :=
  if 0 < tateDisc w then 2 else 1

theorem cInfFromDisc_sound (w : WeierstrassModel) :
    (cInfFromDisc w = 1 ∨ cInfFromDisc w = 2) ∧
    (cInfFromDisc w = 2 ↔ 0 < tateDisc w) := by
  unfold cInfFromDisc
  split
  · rename_i hpos
    exact ⟨Or.inr rfl, ⟨fun _ => hpos, fun _ => rfl⟩⟩
  · rename_i hnpos
    exact ⟨Or.inl rfl, ⟨fun h => absurd h (by decide), fun h => False.elim (hnpos h)⟩⟩

/-- Explicit mathematical signature separating **Strong BSD** (leading coefficient formula)
    from Weak BSD (which asserts only `ord_{s=1} L(E,s) = r`).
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

/-- Non-degenerate Strong BSD target predicate anchored to a concrete minimal
    Weierstrass model `w`: requires nonsingular `tateDisc w ≠ 0`, `tateDisc w = w.disc`,
    and binds `S.cInf = cInfFromDisc w` (`c∞ = 2 ↔ Δ(E) > 0`), preventing dummy `1 = 1`
    unanchored instances. -/
def StrongBSDLeadingCoeffHolds (w : WeierstrassModel) (S : StrongBSDLeadingCoeffSpec) : Prop :=
  S.isNonCM = true ∧
  2 ≤ S.rank ∧
  0 < S.conductor ∧
  tateDisc w ≠ 0 ∧
  tateDisc w = w.disc ∧
  S.cInf = cInfFromDisc w ∧
  0 < S.tors ∧
  0 < S.tamProd ∧
  0 < S.shaOrder ∧
  0 < S.lrDen ∧
  0 < S.omegaReal ∧
  0 < S.regNum ∧
  0 < S.scaleDen ∧
  S.lrNum * (S.tors * S.tors) * S.scaleDen =
    S.shaOrder * S.omegaReal * S.cInf * S.regNum * S.tamProd * S.lrDen

/-- Full vertical provenance specification tying a `FiveGateCertV2` certificate directly
    to its minimal `WeierstrassModel`: enforces `tateDisc w = w.disc`, all 5 gates in
    `checkCertV2`, AND primality, good reduction (`disc ≢ 0 mod q`), and exact Frobenius
    traces from `w` for **all four primes `p`, `l1`, `l2`, `l3`** (closing `l3/al3` gap). -/
def CertV2ProvenanceValid (w : WeierstrassModel) (c : FiveGateCertV2) : Prop :=
  tateDisc w = w.disc ∧
  checkCertV2 c = true ∧
  checkApProvenance w c.p c.ap = true ∧
  checkApProvenance w c.l1 c.al1 = true ∧
  checkApProvenance w c.l2 c.al2 = true ∧
  checkApProvenance w c.l3 c.al3 = true

/-- **Layer-3 Soundness Bridge:** Any certificate satisfying `CertV2ProvenanceValid w c`
    has verified Tate discriminant `tateDisc w = w.disc`, genuinely prime `p, l1, l2, l3`,
    good reduction (`disc ≢ 0 mod q`) at all four primes, and kernel-certified Frobenius
    traces `ap, al1, al2, al3` computed directly from `w`. -/
theorem certV2_provenance_implies_prime_good_red (w : WeierstrassModel) (c : FiveGateCertV2)
    (h : CertV2ProvenanceValid w c) :
    tateDisc w = w.disc ∧
    (2 ≤ c.p ∧ ∀ d, 2 ≤ d → d < c.p → ¬ (d ∣ c.p)) ∧
    (2 ≤ c.l1 ∧ ∀ d, 2 ≤ d → d < c.l1 → ¬ (d ∣ c.l1)) ∧
    (2 ≤ c.l2 ∧ ∀ d, 2 ≤ d → d < c.l2 → ¬ (d ∣ c.l2)) ∧
    (2 ≤ c.l3 ∧ ∀ d, 2 ≤ d → d < c.l3 → ¬ (d ∣ c.l3)) ∧
    ((w.disc % (c.p : Int) + (c.p : Int)) % (c.p : Int) ≠ 0) ∧
    ((w.disc % (c.l1 : Int) + (c.l1 : Int)) % (c.l1 : Int) ≠ 0) ∧
    ((w.disc % (c.l2 : Int) + (c.l2 : Int)) % (c.l2 : Int) ≠ 0) ∧
    ((w.disc % (c.l3 : Int) + (c.l3 : Int)) % (c.l3 : Int) ≠ 0) ∧
    apFromWeierstrass w c.p = c.ap ∧
    apFromWeierstrass w c.l1 = c.al1 ∧
    apFromWeierstrass w c.l2 = c.al2 ∧
    apFromWeierstrass w c.l3 = c.al3 := by
  rcases h with ⟨htd, _, hp, hl1, hl2, hl3⟩
  have hdp := weierstrass_disc_nonzero_mod w c.p c.ap hp
  have hdl1 := weierstrass_disc_nonzero_mod w c.l1 c.al1 hl1
  have hdl2 := weierstrass_disc_nonzero_mod w c.l2 c.al2 hl2
  have hdl3 := weierstrass_disc_nonzero_mod w c.l3 c.al3 hl3
  have hap := ap_provenance_sound w c.p c.ap hp
  have hal1 := ap_provenance_sound w c.l1 c.al1 hl1
  have hal2 := ap_provenance_sound w c.l2 c.al2 hl2
  have hal3 := ap_provenance_sound w c.l3 c.al3 hl3
  exact ⟨htd,
         isPrimeNat_sound c.p hdp.1,
         isPrimeNat_sound c.l1 hdl1.1,
         isPrimeNat_sound c.l2 hdl2.1,
         isPrimeNat_sound c.l3 hdl3.1,
         hdp.2, hdl1.2, hdl2.2, hdl3.2,
         hap.2, hal1.2, hal2.2, hal3.2⟩

/-- **Layer-3 Anti-Vacuity Negative Guard:** Pairing any certificate having `p = 5`
    with the singular cuspidal model `y² = x³` (`disc = 0`) is provably rejected. -/
theorem strong_bsd_provenance_rejects_singular (c : FiveGateCertV2) (hp5 : c.p = 5) (hap0 : c.ap = 0) :
    ¬ CertV2ProvenanceValid singularCuspidal c := by
  intro h
  have hcheck := h.2.2.1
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Minimal Weierstrass models for all **9/9** Archimedean Strong BSD curves in
    `BSDRank2.StrongArchimedeanBSDCAP` (`389a1` r=2, `433a1` r=2, `5077a1` r=3,
    `24546a1` r=3, `234446a1` r=4, `19047851a1` r=5 with `#Sha = 1`; and
    `194040co6`, `194766c4`, `226005g3` r=2 with `#Sha = 4`), cross-checked via
    PARI/GP `ellinit` and Python Tate discriminant. -/
def archModel389a1      : WeierstrassModel := { label := "389a1",      a1 := 0, a2 := 1,  a3 := 1, a4 := -2,         a6 := 0,              disc := 389 }
def archModel433a1      : WeierstrassModel := { label := "433a1",      a1 := 1, a2 := 0,  a3 := 0, a4 := 0,          a6 := 1,              disc := -433 }
def archModel5077a1     : WeierstrassModel := { label := "5077a1",     a1 := 0, a2 := 0,  a3 := 1, a4 := -7,         a6 := 6,              disc := 5077 }
def archModel24546a1    : WeierstrassModel := { label := "24546a1",    a1 := 1, a2 := 1,  a3 := 0, a4 := -39,        a6 := 81,             disc := -147276 }
def archModel234446a1   : WeierstrassModel := { label := "234446a1",   a1 := 1, a2 := -1, a3 := 0, a4 := -79,        a6 := 289,            disc := 468892 }
def archModel19047851a1 : WeierstrassModel := { label := "19047851a1", a1 := 0, a2 := 0,  a3 := 1, a4 := -79,        a6 := 342,            disc := -19047851 }
def archModel194040co6  : WeierstrassModel := { label := "194040co6",  a1 := 0, a2 := 0,  a3 := 0, a4 := -456382227, a6 := -3752677112114, disc := 4260366878423040 }
def archModel194766c4   : WeierstrassModel := { label := "194766c4",   a1 := 1, a2 := 0,  a3 := 0, a4 := -2077504,   a6 := -1152726172,    disc := 389532 }
def archModel226005g3   : WeierstrassModel := { label := "226005g3",   a1 := 1, a2 := 1,  a3 := 1, a4 := -268695,    a6 := 67104702,       disc := -710275594654926105 }

/-- **Archimedean `cInf` Bridge (4 Flagship Curves):** Proves directly inside the
    Lean 4.36.0 kernel that `cInf` matches `cInfFromDisc` (via `tateDisc`) for
    `389a1`, `433a1`, `5077a1`, and `24546a1`. -/
theorem arch_flagship_cInf_matches_tateDisc :
    tateDisc archModel389a1 = archModel389a1.disc ∧
    BSDRank2.strongArchBSD_389a1.cInf = cInfFromDisc archModel389a1 ∧
    tateDisc archModel433a1 = archModel433a1.disc ∧
    BSDRank2.strongArchBSD_433a1.cInf = cInfFromDisc archModel433a1 ∧
    tateDisc archModel5077a1 = archModel5077a1.disc ∧
    BSDRank2.strongArchBSD_5077a1.cInf = cInfFromDisc archModel5077a1 ∧
    tateDisc archModel24546a1 = archModel24546a1.disc ∧
    BSDRank2.strongArchBSD_24546a1.cInf = cInfFromDisc archModel24546a1 := by
  decide

/-- **Complete 9/9 Archimedean `cInf` Bridge:** Extends `tateDisc` and `cInfFromDisc`
    verification to ALL 9 curves in `BSDRank2.StrongArchimedeanBSDCAP` (including
    `r = 4`, `r = 5`, and all three `#Sha = 4` curves). -/
theorem arch_all9_cInf_matches_tateDisc :
    tateDisc archModel234446a1 = archModel234446a1.disc ∧
    BSDRank2.strongArchBSD_234446a1.cInf = cInfFromDisc archModel234446a1 ∧
    tateDisc archModel19047851a1 = archModel19047851a1.disc ∧
    BSDRank2.strongArchBSD_19047851a1.cInf = cInfFromDisc archModel19047851a1 ∧
    tateDisc archModel194040co6 = archModel194040co6.disc ∧
    BSDRank2.strongArchBSD_194040co6.cInf = cInfFromDisc archModel194040co6 ∧
    tateDisc archModel194766c4 = archModel194766c4.disc ∧
    BSDRank2.strongArchBSD_194766c4.cInf = cInfFromDisc archModel194766c4 ∧
    tateDisc archModel226005g3 = archModel226005g3.disc ∧
    BSDRank2.strongArchBSD_226005g3.cInf = cInfFromDisc archModel226005g3 := by
  decide

/-- **Universal General-Weierstrass Non-Singularity Theorem (Silverman AEC III.1.4(a), pure Core):**
    For EVERY general Weierstrass model `w` over `ℤ`, modulus `q : Int`, and affine point `(x, y)`,
    if `q` does not divide `6^12 * tateDisc w` (`= 2176782336 * tateDisc w`, which holds for every
    prime `q ≥ 5` with `q ∤ tateDisc w`), then `(x, y)` cannot simultaneously lie on
    `y² + a₁xy + a₃y ≡ x³ + a₂x² + a₄x + a₆ (mod q)` and vanish both Jacobian partial derivatives
    `2y + a₁x + a₃ ≡ 0 (mod q)` and `a₁y - (3x² + 2a₂x + a₄) ≡ 0 (mod q)`.
    Proved by reducing directly to `BSDCertVertical.short_weierstrass_good_red_nonsingular`. -/
  theorem general_weierstrass_good_red_nonsingular (w : WeierstrassModel) (q x y : Int)
    (hgood : ¬ (q ∣ (2176782336 * tateDisc w)))
    (hcurve : q ∣ (y * y + w.a1 * x * y + w.a3 * y -
                   (x * x * x + w.a2 * x * x + w.a4 * x + w.a6)))
    (hdy : q ∣ (2 * y + w.a1 * x + w.a3))
    (hdx : q ∣ (w.a1 * y - (3 * x * x + 2 * w.a2 * x + w.a4))) : False := by
  let a1 : Int := w.a1
  let a2 : Int := w.a2
  let a3 : Int := w.a3
  let a4 : Int := w.a4
  let a6 : Int := w.a6
  let b2 : Int := a1 * a1 + 4 * a2
  let b4 : Int := 2 * a4 + a1 * a3
  let b6 : Int := a3 * a3 + 4 * a6
  let b8 : Int := a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
  let u  : Int := b2 * b2
  let c4 : Int := u - 24 * b4
  let c6 : Int := 36 * (b2 * b4) - u * b2 - 216 * b6
  let A  : Int := -27 * c4
  let B  : Int := -54 * c6
  let X  : Int := 36 * x + 3 * b2
  let Fy : Int := 2 * y + a1 * x + a3
  let Y  : Int := 108 * Fy
  have dvd_mul_r : ∀ {a b c : Int}, a ∣ c → a ∣ b * c :=
    fun {a b _} ⟨k, hk⟩ => ⟨b * k, by rw [hk, ← Int.mul_assoc, Int.mul_comm b a, Int.mul_assoc]⟩
  have dvd_sub_h : ∀ {a b c : Int}, a ∣ b → a ∣ c → a ∣ b - c :=
    fun ⟨k1, hk1⟩ ⟨k2, hk2⟩ => ⟨k1 - k2, by rw [hk1, hk2, Int.mul_sub]⟩
  have m2 : ∀ (k1 k2 p1 p2 : Int), (k1 * p1) * (k2 * p2) = (k1 * k2) * (p1 * p2) := fun k1 k2 p1 p2 => by
    calc (k1 * p1) * (k2 * p2)
        = k1 * (p1 * (k2 * p2)) := Int.mul_assoc k1 p1 (k2 * p2)
      _ = k1 * ((k2 * p2) * p1) := by rw [Int.mul_comm p1 (k2 * p2)]
      _ = k1 * (k2 * (p2 * p1)) := by rw [Int.mul_assoc k2 p2 p1]
      _ = (k1 * k2) * (p2 * p1) := (Int.mul_assoc k1 k2 (p2 * p1)).symm
      _ = (k1 * k2) * (p1 * p2) := by rw [Int.mul_comm p2 p1]
  have h_4b8 : 4 * b8 = b2 * b6 - b4 * b4 := by
    have e1 : (a1 * a1) * (4 * a6) = 4 * (a1 * a1 * a6) := by
      rw [Int.mul_comm (a1 * a1) (4 * a6), Int.mul_assoc 4 a6 (a1 * a1), Int.mul_comm a6 (a1 * a1)]
    have e2 : (4 * a2) * (a3 * a3) = 4 * (a2 * a3 * a3) := by
      rw [Int.mul_assoc 4 a2 (a3 * a3), Int.mul_assoc a2 a3 a3]
    have e3 : (4 * a2) * (4 * a6) = 16 * (a2 * a6) := by
      rw [m2 4 4 a2 a6]; rfl
    have e4 : (2 * a4) * (2 * a4) = 4 * (a4 * a4) := by
      rw [m2 2 2 a4 a4]; rfl
    have e5 : (2 * a4) * (a1 * a3) = 2 * (a1 * a3 * a4) := by
      rw [Int.mul_assoc 2 a4 (a1 * a3), Int.mul_comm a4 (a1 * a3)]
    have e6 : (a1 * a3) * (2 * a4) = 2 * (a1 * a3 * a4) := by
      rw [Int.mul_comm (a1 * a3) (2 * a4), e5]
    have e7 : (a1 * a3) * (a1 * a3) = (a1 * a1) * (a3 * a3) := m2 a1 a1 a3 a3
    have e8 : 4 * a2 * a6 = 4 * (a2 * a6) := Int.mul_assoc 4 a2 a6
    simp only [b2, b4, b6, b8, Int.mul_add, Int.add_mul, Int.mul_sub, e1, e2, e3, e4, e5, e6, e7, e8]
    omega
  have h_c4c6 : c4 * c4 * c4 - c6 * c6 =
      1728 * (9 * b2 * b4 * b6 - u * b8 - 8 * b4 * b4 * b4 - 27 * b6 * b6) := by
    have hc4_2 : c4 * c4 = u * u - 48 * (u * b4) + 576 * (b4 * b4) := by
      have p1 : u * (24 * b4) = 24 * (u * b4) := by
        rw [Int.mul_comm u (24 * b4), Int.mul_assoc 24 b4 u, Int.mul_comm b4 u]
      have p2 : (24 * b4) * u = 24 * (u * b4) := by
        rw [Int.mul_comm (24 * b4) u, p1]
      have p3 : (24 * b4) * (24 * b4) = 576 * (b4 * b4) := by
        rw [m2 24 24 b4 b4]; rfl
      simp only [c4, Int.sub_mul, Int.mul_sub, p1, p2, p3]
      omega
    have hc4_3 : c4 * c4 * c4 =
        u * u * u - 72 * (u * u * b4) + 1728 * (u * (b4 * b4)) - 13824 * (b4 * b4 * b4) := by
      have q1 : (48 * (u * b4)) * u = 48 * (u * u * b4) := by
        rw [Int.mul_assoc 48 (u * b4) u, Int.mul_comm (u * b4) u, ← Int.mul_assoc u u b4]
      have q2 : (576 * (b4 * b4)) * u = 576 * (u * (b4 * b4)) := by
        rw [Int.mul_assoc 576 (b4 * b4) u, Int.mul_comm (b4 * b4) u]
      have q3 : (u * u) * (24 * b4) = 24 * (u * u * b4) := by
        rw [Int.mul_comm (u * u) (24 * b4), Int.mul_assoc 24 b4 (u * u), Int.mul_comm b4 (u * u)]
      have q4 : (48 * (u * b4)) * (24 * b4) = 1152 * (u * (b4 * b4)) := by
        rw [m2 48 24 (u * b4) b4, Int.mul_assoc u b4 b4]; rfl
      have q5 : (576 * (b4 * b4)) * (24 * b4) = 13824 * (b4 * b4 * b4) := by
        rw [m2 576 24 (b4 * b4) b4]; rfl
      rw [hc4_2]
      simp only [c4, Int.mul_sub, Int.sub_mul, Int.add_mul, q1, q2, q3, q4, q5]
      omega
    have hc6_2 : c6 * c6 =
        1296 * (u * (b4 * b4)) - 72 * (u * u * b4) + u * u * u -
        15552 * (b2 * b4 * b6) + 432 * (u * (b2 * b6)) + 46656 * (b6 * b6) := by
      let t1 : Int := 36 * (b2 * b4) - u * b2
      have ht1 : t1 * t1 = 1296 * (u * (b4 * b4)) - 72 * (u * u * b4) + u * u * u := by
        have r1 : (36 * (b2 * b4)) * (36 * (b2 * b4)) = 1296 * (u * (b4 * b4)) := by
          rw [m2 36 36 (b2 * b4) (b2 * b4), m2 b2 b2 b4 b4]; rfl
        have r2 : (36 * (b2 * b4)) * (u * b2) = 36 * (u * u * b4) := by
          calc (36 * (b2 * b4)) * (u * b2)
              = 36 * ((b2 * b4) * (u * b2)) := Int.mul_assoc 36 (b2 * b4) (u * b2)
            _ = 36 * ((b2 * u) * (b4 * b2)) := by rw [m2 b2 u b4 b2]
            _ = 36 * ((b2 * u) * (b2 * b4)) := by rw [Int.mul_comm b4 b2]
            _ = 36 * ((b2 * b2) * (u * b4)) := by rw [m2 b2 b2 u b4]
            _ = 36 * (u * u * b4) := by rw [← Int.mul_assoc u u b4]
        have r3 : (u * b2) * (36 * (b2 * b4)) = 36 * (u * u * b4) := by
          rw [Int.mul_comm (u * b2) (36 * (b2 * b4)), r2]
        have r4 : (u * b2) * (u * b2) = u * u * u := by
          rw [m2 u u b2 b2]
        simp only [t1, Int.sub_mul, Int.mul_sub, r1, r2, r3, r4]
        omega
      have s1 : (36 * (b2 * b4)) * (216 * b6) = 7776 * (b2 * b4 * b6) := by
        rw [m2 36 216 (b2 * b4) b6]; rfl
      have s2 : (u * b2) * (216 * b6) = 216 * (u * (b2 * b6)) := by
        rw [Int.mul_comm (u * b2) (216 * b6), Int.mul_assoc 216 b6 (u * b2),
            Int.mul_comm b6 (u * b2), Int.mul_assoc u b2 b6]
      have s3 : (216 * b6) * t1 = t1 * (216 * b6) := Int.mul_comm (216 * b6) t1
      have s4 : (216 * b6) * (216 * b6) = 46656 * (b6 * b6) := by
        rw [m2 216 216 b6 b6]; rfl
      have hc6_def : c6 = t1 - 216 * b6 := rfl
      rw [hc6_def, Int.sub_mul, Int.mul_sub t1 t1 (216 * b6), Int.mul_sub (216 * b6) t1 (216 * b6), s3, s4, ht1]
      simp only [t1, Int.sub_mul, s1, s2]
      omega
    have hub8 : 4 * (u * b8) = u * (b2 * b6) - u * (b4 * b4) := by
      calc 4 * (u * b8)
          = u * (4 * b8) := by rw [← Int.mul_assoc 4 u b8, Int.mul_comm 4 u, Int.mul_assoc u 4 b8]
        _ = u * (b2 * b6 - b4 * b4) := by rw [h_4b8]
        _ = u * (b2 * b6) - u * (b4 * b4) := Int.mul_sub u (b2 * b6) (b4 * b4)
    have h9 : 9 * b2 * b4 * b6 = 9 * (b2 * b4 * b6) := by
      rw [Int.mul_assoc 9 b2 b4, Int.mul_assoc 9 (b2 * b4) b6]
    have h8b4 : 8 * b4 * b4 * b4 = 8 * (b4 * b4 * b4) := by
      rw [Int.mul_assoc 8 b4 b4, Int.mul_assoc 8 (b4 * b4) b4]
    have h27 : 27 * b6 * b6 = 27 * (b6 * b6) := Int.mul_assoc 27 b6 b6
    rw [hc4_3, hc6_2, h9, h8b4, h27]
    omega
  have h_disc_sw : -16 * (4 * A * A * A + 27 * B * B) = 2176782336 * tateDisc w := by
    have hA2 : A * A = 729 * (c4 * c4) := by dsimp only [A]; rw [m2 (-27) (-27) c4 c4]; rfl
    have hA3 : A * A * A = (-19683) * (c4 * c4 * c4) := by
      rw [hA2]; dsimp only [A]; rw [m2 729 (-27) (c4 * c4) c4]; rfl
    have hB2 : B * B = 2916 * (c6 * c6) := by dsimp only [B]; rw [m2 (-54) (-54) c6 c6]; rfl
    have h4A3 : 4 * A * A * A = (-78732) * (c4 * c4 * c4) := by
      rw [Int.mul_assoc 4 A A, Int.mul_assoc 4 (A * A) A, hA3, ← Int.mul_assoc 4 (-19683)]; rfl
    have h27B2 : 27 * B * B = 78732 * (c6 * c6) := by
      rw [Int.mul_assoc 27 B B, hB2, ← Int.mul_assoc 27 2916]; rfl
    have htate : tateDisc w = 9 * b2 * b4 * b6 - u * b8 - 8 * b4 * b4 * b4 - 27 * b6 * b6 := by unfold tateDisc; rfl
    rw [h4A3, h27B2, htate]
    omega  
  have hX2 : X * X = 1296 * (x * x) + 216 * (b2 * x) + 9 * u := by
    have p1 : (36 * x) * (36 * x) = 1296 * (x * x) := by rw [m2 36 36 x x]; rfl
    have p2 : (36 * x) * (3 * b2) = 108 * (b2 * x) := by
      rw [m2 36 3 x b2, Int.mul_comm x b2]; rfl
    have p3 : (3 * b2) * (36 * x) = 108 * (b2 * x) := by rw [m2 3 36 b2 x]; rfl
    have p4 : (3 * b2) * (3 * b2) = 9 * u := by rw [m2 3 3 b2 b2]; rfl
    simp only [X, Int.add_mul, Int.mul_add, p1, p2, p3, p4]
    omega
  have h_dx_eq : 3 * X * X + A =
      (648 * a1) * Fy - 1296 * (a1 * y - (3 * x * x + 2 * a2 * x + a4)) := by
    have h3X2 : 3 * X * X = 3 * (X * X) := Int.mul_assoc 3 X X
    have hb2x : b2 * x = a1 * (a1 * x) + 4 * (a2 * x) := by
      simp only [b2, Int.add_mul, Int.mul_assoc]
    have ha1Fy : (648 * a1) * Fy = 1296 * (a1 * y) + 648 * (a1 * (a1 * x)) + 648 * (a1 * a3) := by
      have f1 : (648 * a1) * (2 * y) = 1296 * (a1 * y) := by rw [m2 648 2 a1 y]; rfl
      have f2 : (648 * a1) * (a1 * x) = 648 * (a1 * (a1 * x)) := Int.mul_assoc 648 a1 (a1 * x)
      have f3 : (648 * a1) * a3 = 648 * (a1 * a3) := Int.mul_assoc 648 a1 a3
      simp only [Fy, Int.mul_add, f1, f2, f3]
    have h3x2 : 3 * x * x = 3 * (x * x) := Int.mul_assoc 3 x x
    have h2a2x : 2 * a2 * x = 2 * (a2 * x) := Int.mul_assoc 2 a2 x
    rw [h3X2, hX2, ha1Fy, h3x2, h2a2x]
    simp only [A, c4, b4, hb2x, Int.mul_add, Int.mul_sub]
    omega
  have h_curve_eq : Y * Y - (X * X * X + A * X + B) =
      46656 * (y * y + a1 * x * y + a3 * y - (x * x * x + a2 * x * x + a4 * x + a6)) := by
    have h_sq_comp : Fy * Fy -
        4 * (y * y + a1 * x * y + a3 * y - (x * x * x + a2 * x * x + a4 * x + a6)) =
        4 * (x * x * x) + b2 * (x * x) + 2 * (b4 * x) + b6 := by
      have p1 : (2 * y) * (2 * y) = 4 * (y * y) := by rw [m2 2 2 y y]; rfl
      have p2 : (2 * y) * (a1 * x) = 2 * (a1 * x * y) := by
        rw [Int.mul_assoc 2 y (a1 * x), Int.mul_comm y (a1 * x)]
      have p3 : (a1 * x) * (2 * y) = 2 * (a1 * x * y) := by
        rw [Int.mul_comm (a1 * x) (2 * y), p2]
      have p4 : (2 * y) * a3 = 2 * (a3 * y) := by
        rw [Int.mul_assoc 2 y a3, Int.mul_comm y a3]
      have p5 : a3 * (2 * y) = 2 * (a3 * y) := by rw [Int.mul_comm a3 (2 * y), p4]
      have p6 : (a1 * x) * (a1 * x) = (a1 * a1) * (x * x) := m2 a1 a1 x x
      have p7 : (a1 * x) * a3 = (a1 * a3) * x := by
        rw [Int.mul_assoc a1 x a3, Int.mul_comm x a3, ← Int.mul_assoc a1 a3 x]
      have p8 : a3 * (a1 * x) = (a1 * a3) * x := by rw [Int.mul_comm a3 (a1 * x), p7]
      have p9 : (4 * a2) * (x * x) = 4 * (a2 * x * x) := by
        rw [Int.mul_assoc 4 a2 (x * x), Int.mul_assoc a2 x x]
      have p10 : (2 * a4) * x = 2 * (a4 * x) := Int.mul_assoc 2 a4 x
      simp only [Fy, b2, b4, b6, Int.add_mul, Int.mul_add, Int.mul_sub,
                 p1, p2, p3, p4, p5, p6, p7, p8, p9, p10]
      omega
    have h_cubic : X * X * X + A * X + B =
        11664 * (4 * (x * x * x) + b2 * (x * x) + 2 * (b4 * x) + b6) := by
      have c1 : (1296 * (x * x)) * (36 * x) = 46656 * (x * x * x) := by
        rw [m2 1296 36 (x * x) x]; rfl
      have c2 : (216 * (b2 * x)) * (36 * x) = 7776 * (b2 * (x * x)) := by
        rw [m2 216 36 (b2 * x) x, Int.mul_assoc b2 x x]; rfl
      have c3 : (9 * u) * (36 * x) = 324 * (u * x) := by rw [m2 9 36 u x]; rfl
      have c4m : (1296 * (x * x)) * (3 * b2) = 3888 * (b2 * (x * x)) := by
        rw [m2 1296 3 (x * x) b2, Int.mul_comm (x * x) b2]; rfl
      have c5 : (216 * (b2 * x)) * (3 * b2) = 648 * (u * x) := by
        calc (216 * (b2 * x)) * (3 * b2)
            = (216 * 3) * ((b2 * x) * b2) := m2 216 3 (b2 * x) b2
          _ = 648 * (b2 * (b2 * x)) := by rw [Int.mul_comm (b2 * x) b2]; rfl
          _ = 648 * (u * x) := by rw [← Int.mul_assoc b2 b2 x]
      have c6m : (9 * u) * (3 * b2) = 27 * (u * b2) := by rw [m2 9 3 u b2]; rfl
      have a1m : (-27 * u) * (36 * x) = (-972) * (u * x) := by rw [m2 (-27) 36 u x]; rfl
      have a2m : (-27 * u) * (3 * b2) = (-81) * (u * b2) := by rw [m2 (-27) 3 u b2]; rfl
      have hAX : A * X = (-972) * (u * x) - 81 * (u * b2) + 23328 * (b4 * x) + 1944 * (b2 * b4) := by
        have hA_exp : A * X = (-27 * u) * X - (-27 * (24 * b4)) * X := by
          simp only [A, c4, Int.mul_sub, Int.sub_mul]
        have h27_24 : (-27) * (24 * b4) = (-648) * b4 := by rw [← Int.mul_assoc (-27) 24 b4]; rfl
        have h648x : ((-648) * b4) * (36 * x) = (-23328) * (b4 * x) := by
          rw [m2 (-648) 36 b4 x]; rfl
        have h648b : ((-648) * b4) * (3 * b2) = (-1944) * (b2 * b4) := by
          rw [m2 (-648) 3 b4 b2, Int.mul_comm b4 b2]; rfl
        rw [hA_exp, h27_24]
        simp only [X, Int.mul_add, a1m, a2m, h648x, h648b]
        omega
      have hB_exp : B = (-1944) * (b2 * b4) + 54 * (u * b2) + 11664 * b6 := by
        simp only [B, c6, Int.mul_sub]
        omega
      rw [hX2, hAX, hB_exp]
      simp only [X, Int.add_mul, Int.mul_add, c1, c2, c3, c4m, c5, c6m]
      omega
    have hY2 : Y * Y = 11664 * (Fy * Fy) := by dsimp only [Y]; rw [m2 108 108 Fy Fy]; rfl
    rw [hY2, h_cubic]
    omega
  have hgood_sw : ¬ (q ∣ (-16 * (4 * A * A * A + 27 * B * B))) := by
    rw [h_disc_sw]; exact hgood
  have hcurve_sw : q ∣ (Y * Y - (X * X * X + A * X + B)) := by
    rw [h_curve_eq]; exact dvd_mul_r hcurve
  have hdy_sw : q ∣ (2 * Y) := dvd_mul_r (dvd_mul_r hdy)
  have hdx_sw : q ∣ (3 * X * X + A) := by
    rw [h_dx_eq]; exact dvd_sub_h (dvd_mul_r hdy) (dvd_mul_r hdx)
  exact BSDCertVertical.short_weierstrass_good_red_nonsingular q A B X Y
    hgood_sw hcurve_sw hdy_sw hdx_sw

/-- **Universal Prime `q ≥ 5` General-Weierstrass Non-Singularity (Silverman AEC III.1.4(a), pure Core):**
    Eliminates the `6^12` transformation factor completely: for EVERY general Weierstrass model `w`,
    every prime `q ≥ 5` (`isPrimeNat q = true`) not dividing `tateDisc w`, and every affine point
    `(x, y) : Int × Int`, `(x, y)` cannot be a singular point of `w` modulo `q`. -/
theorem general_weierstrass_prime_ge5_nonsingular (w : WeierstrassModel) (q : Nat) (x y : Int)
    (hq_prime : isPrimeNat q = true) (hq5 : 5 ≤ q)
    (hgood : ¬ ((q : Int) ∣ tateDisc w))
    (hcurve : (q : Int) ∣ (y * y + w.a1 * x * y + w.a3 * y -
                           (x * x * x + w.a2 * x * x + w.a4 * x + w.a6)))
    (hdy : (q : Int) ∣ (2 * y + w.a1 * x + w.a3))
    (hdx : (q : Int) ∣ (w.a1 * y - (3 * x * x + 2 * w.a2 * x + w.a4))) : False := by
  have ⟨_, hdiv⟩ := isPrimeNat_sound q hq_prime
  have hnot2 : ¬ (2 ∣ q) := hdiv 2 (by omega) (by omega)
  have hnot3 : ¬ (3 ∣ q) := hdiv 3 (by omega) (by omega)
  have hq_mod2 : q % 2 = 1 := by
    have hlt : q % 2 < 2 := Nat.mod_lt q (by omega)
    have hne : q % 2 ≠ 0 := fun h0 => hnot2 ⟨q / 2, by omega⟩
    omega
  have hq_mod3 : q % 3 = 1 ∨ q % 3 = 2 := by
    have hlt : q % 3 < 3 := Nat.mod_lt q (by omega)
    have hne : q % 3 ≠ 0 := fun h0 => hnot3 ⟨q / 3, by omega⟩
    omega
  have cancel2 : ∀ a : Int, (q : Int) ∣ 2 * a → (q : Int) ∣ a := by
    intro a ⟨k, hk⟩
    refine ⟨a - ((q / 2 : Nat) : Int) * k, ?_⟩
    have hq_eq : (q : Int) = 2 * ((q / 2 : Nat) : Int) + 1 := by omega
    have hmk : ((q / 2 : Nat) : Int) * (2 * a) = ((q / 2 : Nat) : Int) * ((q : Int) * k) := by
      rw [hk]
    have h1 : (q : Int) * (a - ((q / 2 : Nat) : Int) * k) =
        (q : Int) * a - ((q / 2 : Nat) : Int) * ((q : Int) * k) := by
      rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (q : Int) ((q / 2 : Nat) : Int), Int.mul_assoc]
    have h2 : (q : Int) * a = 2 * (((q / 2 : Nat) : Int) * a) + a := by
      rw [hq_eq, Int.add_mul, Int.one_mul, Int.mul_assoc]
    have h3 : ((q / 2 : Nat) : Int) * (2 * a) = 2 * (((q / 2 : Nat) : Int) * a) := by
      rw [← Int.mul_assoc, Int.mul_comm ((q / 2 : Nat) : Int) 2, Int.mul_assoc]
    rw [h1, ← hmk, h2, h3]
    omega
  have cancel3 : ∀ a : Int, (q : Int) ∣ 3 * a → (q : Int) ∣ a := by
    intro a ⟨k, hk⟩
    rcases hq_mod3 with h31 | h32
    · refine ⟨a - ((q / 3 : Nat) : Int) * k, ?_⟩
      have hq_eq : (q : Int) = 3 * ((q / 3 : Nat) : Int) + 1 := by omega
      have hmk : ((q / 3 : Nat) : Int) * (3 * a) = ((q / 3 : Nat) : Int) * ((q : Int) * k) := by
        rw [hk]
      have h1 : (q : Int) * (a - ((q / 3 : Nat) : Int) * k) =
          (q : Int) * a - ((q / 3 : Nat) : Int) * ((q : Int) * k) := by
        rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (q : Int) ((q / 3 : Nat) : Int), Int.mul_assoc]
      have h2 : (q : Int) * a = 3 * (((q / 3 : Nat) : Int) * a) + a := by
        rw [hq_eq, Int.add_mul, Int.one_mul, Int.mul_assoc]
      have h3 : ((q / 3 : Nat) : Int) * (3 * a) = 3 * (((q / 3 : Nat) : Int) * a) := by
        rw [← Int.mul_assoc, Int.mul_comm ((q / 3 : Nat) : Int) 3, Int.mul_assoc]
      rw [h1, ← hmk, h2, h3]
      omega
    · apply cancel2 a
      refine ⟨a - ((q / 3 : Nat) : Int) * k, ?_⟩
      have hq_eq : (q : Int) = 3 * ((q / 3 : Nat) : Int) + 2 := by omega
      have hmk : ((q / 3 : Nat) : Int) * (3 * a) = ((q / 3 : Nat) : Int) * ((q : Int) * k) := by
        rw [hk]
      have h1 : (q : Int) * (a - ((q / 3 : Nat) : Int) * k) =
          (q : Int) * a - ((q / 3 : Nat) : Int) * ((q : Int) * k) := by
        rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (q : Int) ((q / 3 : Nat) : Int), Int.mul_assoc]
      have h2 : (q : Int) * a = 3 * (((q / 3 : Nat) : Int) * a) + 2 * a := by
        rw [hq_eq, Int.add_mul, Int.mul_assoc]
      have h3 : ((q / 3 : Nat) : Int) * (3 * a) = 3 * (((q / 3 : Nat) : Int) * a) := by
        rw [← Int.mul_assoc, Int.mul_comm ((q / 3 : Nat) : Int) 3, Int.mul_assoc]
      rw [h1, ← hmk, h2, h3]
      omega
  have cancel6 : ∀ a : Int, (q : Int) ∣ 6 * a → (q : Int) ∣ a := by
    intro a h6
    have h23 : (q : Int) ∣ 2 * (3 * a) := by
      have heq : 6 * a = 2 * (3 * a) := by omega
      rw [← heq]; exact h6
    exact cancel3 a (cancel2 (3 * a) h23)
  have hgood6 : ¬ ((q : Int) ∣ (2176782336 * tateDisc w)) := by
    intro hbig
    apply hgood
    have hsplit : 2176782336 * tateDisc w =
        6 * (6 * (6 * (6 * (6 * (6 * (6 * (6 * (6 * (6 * (6 * (6 * tateDisc w))))))))))) := by
      omega
    rw [hsplit] at hbig
    exact cancel6 _ (cancel6 _ (cancel6 _ (cancel6 _ (cancel6 _ (cancel6 _
      (cancel6 _ (cancel6 _ (cancel6 _ (cancel6 _ (cancel6 _ (cancel6 _ hbig)))))))))))
  exact general_weierstrass_good_red_nonsingular w (q : Int) x y hgood6 hcurve hdy hdx
/-- **End-to-End Smoothness Bridge for `CoreV2` Certificates (Silverman AEC III.1.4(a)):**
    Every certificate `c : FiveGateCertV2` and model `w : WeierstrassModel` satisfying
    `CertV2ProvenanceValid w c` has affinely smooth (non-singular) reduction modulo `c.p`:
    no affine point `(x, y) : Int × Int` can vanish the curve equation and both Jacobian partials
    modulo `c.p`. -/
theorem certV2_provenance_implies_smooth_mod_p (w : WeierstrassModel) (c : FiveGateCertV2)
    (h : CertV2ProvenanceValid w c) (x y : Int)
    (hcurve : (c.p : Int) ∣ (y * y + w.a1 * x * y + w.a3 * y -
                             (x * x * x + w.a2 * x * x + w.a4 * x + w.a6)))
    (hdy : (c.p : Int) ∣ (2 * y + w.a1 * x + w.a3))
    (hdx : (c.p : Int) ∣ (w.a1 * y - (3 * x * x + 2 * w.a2 * x + w.a4))) : False := by
  rcases h with ⟨htd, hchk, hp, _, _, _⟩
  unfold checkCertV2 at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have h01 := hchk.1.1.1.1.1.1.1.1.1
  have hp5 : 5 ≤ c.p := h01.1.1.1.1.1
  have hprime : isPrimeNat c.p = true := h01.1.1.1.1.2
  have hdp := weierstrass_disc_nonzero_mod w c.p c.ap hp
  have hgood : ¬ ((c.p : Int) ∣ tateDisc w) := by
    intro ⟨k, hk⟩
    apply hdp.2
    rw [← htd, hk, Int.mul_emod_right, Int.zero_add, Int.emod_self]
  exact general_weierstrass_prime_ge5_nonsingular w c.p x y hprime hp5 hgood hcurve hdy hdx
  /-- Unimodular integer Weierstrass coordinate change `(x, y) ↦ (x + r, y + s·x + t)`
    (Silverman AEC III.1 Table 1.2, `u = 1`), preserving minimal-model discriminant. -/
def weierstrassShift (w : WeierstrassModel) (r s t : Int) : WeierstrassModel :=
  { label := w.label
    a1    := w.a1 + 2 * s
    a2    := w.a2 - s * w.a1 + 3 * r - s * s
    a3    := w.a3 + r * w.a1 + 2 * t
    a4    := w.a4 - s * w.a3 + 2 * r * w.a2 - (t + r * s) * w.a1 + 3 * r * r - 2 * s * t
    a6    := w.a6 + r * w.a4 + r * r * w.a2 + r * r * r - t * w.a3 - t * t - r * t * w.a1
    disc  := w.disc }

/-- Classical Silverman AEC III.1 identity `c4³ - c6² = 1728 · Δ(E)` over `ℤ` (pure Core). -/
theorem tateDisc_c4_c6_eq (w : WeierstrassModel) :
    let b2 := w.a1 * w.a1 + 4 * w.a2
    let b4 := 2 * w.a4 + w.a1 * w.a3
    let b6 := w.a3 * w.a3 + 4 * w.a6
    let u  := b2 * b2
    let c4 := u - 24 * b4
    let c6 := 36 * (b2 * b4) - u * b2 - 216 * b6
    c4 * c4 * c4 - c6 * c6 = 1728 * tateDisc w := by
  dsimp only
  let a1 : Int := w.a1
  let a2 : Int := w.a2
  let a3 : Int := w.a3
  let a4 : Int := w.a4
  let a6 : Int := w.a6
  let b2 : Int := a1 * a1 + 4 * a2
  let b4 : Int := 2 * a4 + a1 * a3
  let b6 : Int := a3 * a3 + 4 * a6
  let b8 : Int := a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
  let u  : Int := b2 * b2
  let c4 : Int := u - 24 * b4
  let c6 : Int := 36 * (b2 * b4) - u * b2 - 216 * b6
  have m2 : ∀ (k1 k2 p1 p2 : Int), (k1 * p1) * (k2 * p2) = (k1 * k2) * (p1 * p2) := fun k1 k2 p1 p2 => by
    calc (k1 * p1) * (k2 * p2)
        = k1 * (p1 * (k2 * p2)) := Int.mul_assoc k1 p1 (k2 * p2)
      _ = k1 * ((k2 * p2) * p1) := by rw [Int.mul_comm p1 (k2 * p2)]
      _ = k1 * (k2 * (p2 * p1)) := by rw [Int.mul_assoc k2 p2 p1]
      _ = (k1 * k2) * (p2 * p1) := (Int.mul_assoc k1 k2 (p2 * p1)).symm
      _ = (k1 * k2) * (p1 * p2) := by rw [Int.mul_comm p2 p1]
  have h_4b8 : 4 * b8 = b2 * b6 - b4 * b4 := by
    have e1 : (a1 * a1) * (4 * a6) = 4 * (a1 * a1 * a6) := by
      rw [Int.mul_comm (a1 * a1) (4 * a6), Int.mul_assoc 4 a6 (a1 * a1), Int.mul_comm a6 (a1 * a1)]
    have e2 : (4 * a2) * (a3 * a3) = 4 * (a2 * a3 * a3) := by
      rw [Int.mul_assoc 4 a2 (a3 * a3), Int.mul_assoc a2 a3 a3]
    have e3 : (4 * a2) * (4 * a6) = 16 * (a2 * a6) := by rw [m2 4 4 a2 a6]; rfl
    have e4 : (2 * a4) * (2 * a4) = 4 * (a4 * a4) := by rw [m2 2 2 a4 a4]; rfl
    have e5 : (2 * a4) * (a1 * a3) = 2 * (a1 * a3 * a4) := by
      rw [Int.mul_assoc 2 a4 (a1 * a3), Int.mul_comm a4 (a1 * a3)]
    have e6 : (a1 * a3) * (2 * a4) = 2 * (a1 * a3 * a4) := by
      rw [Int.mul_comm (a1 * a3) (2 * a4), e5]
    have e7 : (a1 * a3) * (a1 * a3) = (a1 * a1) * (a3 * a3) := m2 a1 a1 a3 a3
    have e8 : 4 * a2 * a6 = 4 * (a2 * a6) := Int.mul_assoc 4 a2 a6
    simp only [b2, b4, b6, b8, Int.mul_add, Int.add_mul, Int.mul_sub, e1, e2, e3, e4, e5, e6, e7, e8]
    omega
  have hc4_2 : c4 * c4 = u * u - 48 * (u * b4) + 576 * (b4 * b4) := by
    have p1 : u * (24 * b4) = 24 * (u * b4) := by
      rw [Int.mul_comm u (24 * b4), Int.mul_assoc 24 b4 u, Int.mul_comm b4 u]
    have p2 : (24 * b4) * u = 24 * (u * b4) := by rw [Int.mul_comm (24 * b4) u, p1]
    have p3 : (24 * b4) * (24 * b4) = 576 * (b4 * b4) := by rw [m2 24 24 b4 b4]; rfl
    simp only [c4, Int.sub_mul, Int.mul_sub, p1, p2, p3]
    omega
  have hc4_3 : c4 * c4 * c4 =
      u * u * u - 72 * (u * u * b4) + 1728 * (u * (b4 * b4)) - 13824 * (b4 * b4 * b4) := by
    have q1 : (48 * (u * b4)) * u = 48 * (u * u * b4) := by
      rw [Int.mul_assoc 48 (u * b4) u, Int.mul_comm (u * b4) u, ← Int.mul_assoc u u b4]
    have q2 : (576 * (b4 * b4)) * u = 576 * (u * (b4 * b4)) := by
      rw [Int.mul_assoc 576 (b4 * b4) u, Int.mul_comm (b4 * b4) u]
    have q3 : (u * u) * (24 * b4) = 24 * (u * u * b4) := by
      rw [Int.mul_comm (u * u) (24 * b4), Int.mul_assoc 24 b4 (u * u), Int.mul_comm b4 (u * u)]
    have q4 : (48 * (u * b4)) * (24 * b4) = 1152 * (u * (b4 * b4)) := by
      rw [m2 48 24 (u * b4) b4, Int.mul_assoc u b4 b4]; rfl
    have q5 : (576 * (b4 * b4)) * (24 * b4) = 13824 * (b4 * b4 * b4) := by
      rw [m2 576 24 (b4 * b4) b4]; rfl
    rw [hc4_2]
    simp only [c4, Int.mul_sub, Int.sub_mul, Int.add_mul, q1, q2, q3, q4, q5]
    omega
  have hc6_2 : c6 * c6 =
      1296 * (u * (b4 * b4)) - 72 * (u * u * b4) + u * u * u -
      15552 * (b2 * b4 * b6) + 432 * (u * (b2 * b6)) + 46656 * (b6 * b6) := by
    let t1 : Int := 36 * (b2 * b4) - u * b2
    have ht1 : t1 * t1 = 1296 * (u * (b4 * b4)) - 72 * (u * u * b4) + u * u * u := by
      have r1 : (36 * (b2 * b4)) * (36 * (b2 * b4)) = 1296 * (u * (b4 * b4)) := by
        rw [m2 36 36 (b2 * b4) (b2 * b4), m2 b2 b2 b4 b4]; rfl
      have r2 : (36 * (b2 * b4)) * (u * b2) = 36 * (u * u * b4) := by
        calc (36 * (b2 * b4)) * (u * b2)
            = 36 * ((b2 * b4) * (u * b2)) := Int.mul_assoc 36 (b2 * b4) (u * b2)
          _ = 36 * ((b2 * u) * (b4 * b2)) := by rw [m2 b2 u b4 b2]
          _ = 36 * ((b2 * u) * (b2 * b4)) := by rw [Int.mul_comm b4 b2]
          _ = 36 * ((b2 * b2) * (u * b4)) := by rw [m2 b2 b2 u b4]
          _ = 36 * (u * u * b4) := by rw [← Int.mul_assoc u u b4]
      have r3 : (u * b2) * (36 * (b2 * b4)) = 36 * (u * u * b4) := by
        rw [Int.mul_comm (u * b2) (36 * (b2 * b4)), r2]
      have r4 : (u * b2) * (u * b2) = u * u * u := by rw [m2 u u b2 b2]
      simp only [t1, Int.sub_mul, Int.mul_sub, r1, r2, r3, r4]
      omega
    have s1 : (36 * (b2 * b4)) * (216 * b6) = 7776 * (b2 * b4 * b6) := by
      rw [m2 36 216 (b2 * b4) b6]; rfl
    have s2 : (u * b2) * (216 * b6) = 216 * (u * (b2 * b6)) := by
      rw [Int.mul_comm (u * b2) (216 * b6), Int.mul_assoc 216 b6 (u * b2),
          Int.mul_comm b6 (u * b2), Int.mul_assoc u b2 b6]
    have s3 : (216 * b6) * t1 = t1 * (216 * b6) := Int.mul_comm (216 * b6) t1
    have s4 : (216 * b6) * (216 * b6) = 46656 * (b6 * b6) := by rw [m2 216 216 b6 b6]; rfl
    have hc6_def : c6 = t1 - 216 * b6 := rfl
    rw [hc6_def, Int.sub_mul, Int.mul_sub t1 t1 (216 * b6), Int.mul_sub (216 * b6) t1 (216 * b6), s3, s4, ht1]
    simp only [t1, Int.sub_mul, s1, s2]
    omega
  have hub8 : 4 * (u * b8) = u * (b2 * b6) - u * (b4 * b4) := by
    calc 4 * (u * b8)
        = u * (4 * b8) := by rw [← Int.mul_assoc 4 u b8, Int.mul_comm 4 u, Int.mul_assoc u 4 b8]
      _ = u * (b2 * b6 - b4 * b4) := by rw [h_4b8]
      _ = u * (b2 * b6) - u * (b4 * b4) := Int.mul_sub u (b2 * b6) (b4 * b4)
  have h9 : 9 * b2 * b4 * b6 = 9 * (b2 * b4 * b6) := by
    rw [Int.mul_assoc 9 b2 b4, Int.mul_assoc 9 (b2 * b4) b6]
  have h8b4 : 8 * b4 * b4 * b4 = 8 * (b4 * b4 * b4) := by
    rw [Int.mul_assoc 8 b4 b4, Int.mul_assoc 8 (b4 * b4) b4]
  have h27 : 27 * b6 * b6 = 27 * (b6 * b6) := Int.mul_assoc 27 b6 b6
  have htate : tateDisc w = 9 * b2 * b4 * b6 - u * b8 - 8 * b4 * b4 * b4 - 27 * b6 * b6 := by
    unfold tateDisc; rfl
  change c4 * c4 * c4 - c6 * c6 = 1728 * tateDisc w
  rw [hc4_3, hc6_2, htate, h9, h8b4, h27]
  omega

/-- **Universal Invariance of Tate's Discriminant (Silverman AEC III.1 Table 1.2, pure Core):**
    For EVERY general Weierstrass model `w` and EVERY unimodular integer coordinate shift
    `(r, s, t) ∈ ℤ³`, `tateDisc (weierstrassShift w r s t) = tateDisc w`. -/
theorem tateDisc_weierstrassShift_invariant (w : WeierstrassModel) (r s t : Int) :
    tateDisc (weierstrassShift w r s t) = tateDisc w := by
  let w' := weierstrassShift w r s t
  let a1 : Int := w.a1; let a2 : Int := w.a2; let a3 : Int := w.a3
  let a4 : Int := w.a4; let a6 : Int := w.a6
  let b2 : Int := a1 * a1 + 4 * a2
  let b4 : Int := 2 * a4 + a1 * a3
  let b6 : Int := a3 * a3 + 4 * a6
  let b2' : Int := w'.a1 * w'.a1 + 4 * w'.a2
  let b4' : Int := 2 * w'.a4 + w'.a1 * w'.a3
  let b6' : Int := w'.a3 * w'.a3 + 4 * w'.a6
  let c4 : Int := b2 * b2 - 24 * b4
  let c6 : Int := 36 * (b2 * b4) - b2 * b2 * b2 - 216 * b6
  let c4' : Int := b2' * b2' - 24 * b4'
  let c6' : Int := 36 * (b2' * b4') - b2' * b2' * b2' - 216 * b6'
  have m2 : ∀ (k1 k2 p1 p2 : Int), (k1 * p1) * (k2 * p2) = (k1 * k2) * (p1 * p2) := fun k1 k2 p1 p2 => by
    calc (k1 * p1) * (k2 * p2)
        = k1 * (p1 * (k2 * p2)) := Int.mul_assoc k1 p1 (k2 * p2)
      _ = k1 * ((k2 * p2) * p1) := by rw [Int.mul_comm p1 (k2 * p2)]
      _ = k1 * (k2 * (p2 * p1)) := by rw [Int.mul_assoc k2 p2 p1]
      _ = (k1 * k2) * (p2 * p1) := (Int.mul_assoc k1 k2 (p2 * p1)).symm
      _ = (k1 * k2) * (p1 * p2) := by rw [Int.mul_comm p2 p1]
  have hb2' : b2' = b2 + 12 * r := by
    have p1 : a1 * (2 * s) = 2 * (s * a1) := by
      rw [Int.mul_comm a1 (2 * s), Int.mul_assoc 2 s a1]
    have p2 : (2 * s) * a1 = 2 * (s * a1) := Int.mul_assoc 2 s a1
    have p3 : (2 * s) * (2 * s) = 4 * (s * s) := by rw [m2 2 2 s s]; rfl
    simp only [b2', b2, w', weierstrassShift, a1, a2, Int.add_mul, Int.mul_add, Int.mul_sub, p1, p2, p3]
    omega
  have hb4' : b4' = b4 + r * b2 + 6 * (r * r) := by
    have p1 : a1 * (r * a1) = r * (a1 * a1) := by
      rw [← Int.mul_assoc a1 r a1, Int.mul_comm a1 r, Int.mul_assoc r a1 a1]
    have p2 : a1 * (2 * t) = 2 * (t * a1) := by
      rw [Int.mul_comm a1 (2 * t), Int.mul_assoc 2 t a1]
    have p3 : (2 * s) * a3 = 2 * (s * a3) := Int.mul_assoc 2 s a3
    have p4 : (2 * s) * (r * a1) = 2 * ((r * s) * a1) := by
      rw [Int.mul_assoc 2 s (r * a1), ← Int.mul_assoc s r a1, Int.mul_comm s r]
    have p5 : (2 * s) * (2 * t) = 4 * (s * t) := by rw [m2 2 2 s t]; rfl
    have p6 : 2 * r * a2 = 2 * (r * a2) := Int.mul_assoc 2 r a2
    have p7 : 3 * r * r = 3 * (r * r) := Int.mul_assoc 3 r r
    have p8 : 2 * s * t = 2 * (s * t) := Int.mul_assoc 2 s t
    have p9 : r * (4 * a2) = 4 * (r * a2) := by
      rw [Int.mul_comm r (4 * a2), Int.mul_assoc 4 a2 r, Int.mul_comm a2 r]
    simp only [b4', b4, b2, w', weierstrassShift, a1, a2, a3, a4,
               Int.add_mul, Int.mul_add, Int.mul_sub, p1, p2, p3, p4, p5, p6, p7, p8, p9]
    omega
  have hb6' : b6' = b6 + 2 * (r * b4) + (r * r) * b2 + 4 * (r * r * r) := by
    have p1 : a3 * (r * a1) = r * (a1 * a3) := by
      rw [Int.mul_comm a3 (r * a1), Int.mul_assoc r a1 a3]
    have p2 : (r * a1) * a3 = r * (a1 * a3) := Int.mul_assoc r a1 a3
    have p3 : a3 * (2 * t) = 2 * (t * a3) := by
      rw [Int.mul_comm a3 (2 * t), Int.mul_assoc 2 t a3]
    have p4 : (2 * t) * a3 = 2 * (t * a3) := Int.mul_assoc 2 t a3
    have p5 : (r * a1) * (r * a1) = (r * r) * (a1 * a1) := m2 r r a1 a1
    have p6 : (r * a1) * (2 * t) = 2 * (r * t * a1) := by
      rw [Int.mul_comm (r * a1) (2 * t), Int.mul_assoc 2 t (r * a1),
          ← Int.mul_assoc t r a1, Int.mul_comm t r]
    have p7 : (2 * t) * (r * a1) = 2 * (r * t * a1) := by
      rw [Int.mul_comm (2 * t) (r * a1), p6]
    have p8 : (2 * t) * (2 * t) = 4 * (t * t) := by rw [m2 2 2 t t]; rfl
    have p9 : r * (2 * a4) = 2 * (r * a4) := by
      rw [Int.mul_comm r (2 * a4), Int.mul_assoc 2 a4 r, Int.mul_comm a4 r]
    have p10 : (r * r) * (4 * a2) = 4 * (r * r * a2) := by
      rw [Int.mul_comm (r * r) (4 * a2), Int.mul_assoc 4 a2 (r * r), Int.mul_comm a2 (r * r)]
    simp only [b6', b6, b4, b2, w', weierstrassShift, a1, a2, a3, a4, a6,
               Int.add_mul, Int.mul_add, Int.mul_sub, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10]
    omega
  have hb2'2 : b2' * b2' = b2 * b2 + 24 * (r * b2) + 144 * (r * r) := by
    have q1 : b2 * (12 * r) = 12 * (r * b2) := by
      rw [Int.mul_comm b2 (12 * r), Int.mul_assoc 12 r b2]
    have q2 : (12 * r) * b2 = 12 * (r * b2) := Int.mul_assoc 12 r b2
    have q3 : (12 * r) * (12 * r) = 144 * (r * r) := by rw [m2 12 12 r r]; rfl
    rw [hb2']
    simp only [Int.add_mul, Int.mul_add, q1, q2, q3]
    omega
  have hc4' : c4' = c4 := by
    dsimp only [c4', c4]
    rw [hb2'2, hb4']
    omega
  have hc6' : c6' = c6 := by
    have h_b2'b4' : b2' * b4' =
        b2 * b4 + r * (b2 * b2) + 18 * ((r * r) * b2) + 12 * (r * b4) + 72 * (r * r * r) := by
      have q1 : b2 * (r * b2) = r * (b2 * b2) := by
        rw [← Int.mul_assoc b2 r b2, Int.mul_comm b2 r, Int.mul_assoc r b2 b2]
      have q2 : b2 * (6 * (r * r)) = 6 * ((r * r) * b2) := by
        rw [Int.mul_comm b2 (6 * (r * r)), Int.mul_assoc 6 (r * r) b2]
      have q3 : (12 * r) * b4 = 12 * (r * b4) := Int.mul_assoc 12 r b4
      have q4 : (12 * r) * (r * b2) = 12 * ((r * r) * b2) := by
        rw [Int.mul_assoc 12 r (r * b2), ← Int.mul_assoc r r b2]
      have q5 : (12 * r) * (6 * (r * r)) = 72 * (r * r * r) := by
        rw [m2 12 6 r (r * r), ← Int.mul_assoc r r r]; rfl
      rw [hb2', hb4']
      simp only [Int.add_mul, Int.mul_add, q1, q2, q3, q4, q5]
      omega
    have h_b2'3 : b2' * b2' * b2' =
        b2 * b2 * b2 + 36 * (r * (b2 * b2)) + 432 * ((r * r) * b2) + 1728 * (r * r * r) := by
      have q1 : (24 * (r * b2)) * b2 = 24 * (r * (b2 * b2)) := by
        rw [Int.mul_assoc 24 (r * b2) b2, Int.mul_assoc r b2 b2]
      have q2 : (144 * (r * r)) * b2 = 144 * ((r * r) * b2) := Int.mul_assoc 144 (r * r) b2
      have q3 : (b2 * b2) * (12 * r) = 12 * (r * (b2 * b2)) := by
        rw [Int.mul_comm (b2 * b2) (12 * r), Int.mul_assoc 12 r (b2 * b2)]
      have q4 : (24 * (r * b2)) * (12 * r) = 288 * ((r * r) * b2) := by
        calc (24 * (r * b2)) * (12 * r)
            = (24 * 12) * ((r * b2) * r) := m2 24 12 (r * b2) r
          _ = 288 * (r * (r * b2)) := by rw [Int.mul_comm (r * b2) r]; rfl
          _ = 288 * ((r * r) * b2) := by rw [← Int.mul_assoc r r b2]
      have q5 : (144 * (r * r)) * (12 * r) = 1728 * (r * r * r) := by
        rw [m2 144 12 (r * r) r]; rfl
      rw [hb2'2, hb2']
      simp only [Int.add_mul, Int.mul_add, q1, q2, q3, q4, q5]
      omega
    dsimp only [c6', c6]
    rw [h_b2'b4', h_b2'3, hb6']
    omega
  have h1 : c4' * c4' * c4' - c6' * c6' = 1728 * tateDisc w' := tateDisc_c4_c6_eq w'
  have h2 : c4 * c4 * c4 - c6 * c6 = 1728 * tateDisc w := tateDisc_c4_c6_eq w
  rw [hc4', hc6'] at h1
  change tateDisc w' = tateDisc w
  omega

/-- **Universal Invariance of `cInfFromDisc` (`c∞`):** Real component count is invariant under
    all unimodular integer Weierstrass coordinate shifts `(r, s, t) ∈ ℤ³`. -/
theorem cInfFromDisc_weierstrassShift_invariant (w : WeierstrassModel) (r s t : Int) :
    cInfFromDisc (weierstrassShift w r s t) = cInfFromDisc w := by
  unfold cInfFromDisc
  rw [tateDisc_weierstrassShift_invariant w r s t]
/-- Integral Weierstrass scaling `(a1, a2, a3, a4, a6) ↦ (u·a1, u²·a2, u³·a3, u⁴·a4, u⁶·a6)`
    (Silverman AEC III.1 Table 1.2), scaling Tate's discriminant by `u^12`. -/
def weierstrassScale (w : WeierstrassModel) (u : Int) : WeierstrassModel :=
  let u2 := u * u
  let u3 := u2 * u
  let u4 := u2 * u2
  let u6 := u3 * u3
  { label := w.label
    a1    := u * w.a1
    a2    := u2 * w.a2
    a3    := u3 * w.a3
    a4    := u4 * w.a4
    a6    := u6 * w.a6
    disc  := u6 * u6 * w.disc }

/-- **Universal Scaling Law of Tate's Discriminant (Silverman AEC III.1 Table 1.2, pure Core):**
    For EVERY general Weierstrass model `w` and EVERY `u : Int`,
    `tateDisc (weierstrassScale w u) = u^12 * tateDisc w`. -/
theorem tateDisc_weierstrassScale_eq (w : WeierstrassModel) (u : Int) :
    let u3 := (u * u) * u
    let u6 := u3 * u3
    tateDisc (weierstrassScale w u) = (u6 * u6) * tateDisc w := by
  dsimp only
  let u2 : Int := u * u
  let u3 : Int := u2 * u
  let u4 : Int := u2 * u2
  let u6 : Int := u3 * u3
  let u8 : Int := u4 * u4
  let u12 : Int := u6 * u6
  let a1 : Int := w.a1; let a2 : Int := w.a2; let a3 : Int := w.a3
  let a4 : Int := w.a4; let a6 : Int := w.a6
  let b2 : Int := a1 * a1 + 4 * a2
  let b4 : Int := 2 * a4 + a1 * a3
  let b6 : Int := a3 * a3 + 4 * a6
  let b8 : Int := a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
  let b2' : Int := (u * a1) * (u * a1) + 4 * (u2 * a2)
  let b4' : Int := 2 * (u4 * a4) + (u * a1) * (u3 * a3)
  let b6' : Int := (u3 * a3) * (u3 * a3) + 4 * (u6 * a6)
  let b8' : Int := (u * a1) * (u * a1) * (u6 * a6) + 4 * (u2 * a2) * (u6 * a6) -
                   (u * a1) * (u3 * a3) * (u4 * a4) + (u2 * a2) * (u3 * a3) * (u3 * a3) -
                   (u4 * a4) * (u4 * a4)
  have m2 : ∀ (k1 k2 p1 p2 : Int), (k1 * p1) * (k2 * p2) = (k1 * k2) * (p1 * p2) := fun k1 k2 p1 p2 => by
    calc (k1 * p1) * (k2 * p2)
        = k1 * (p1 * (k2 * p2)) := Int.mul_assoc k1 p1 (k2 * p2)
      _ = k1 * ((k2 * p2) * p1) := by rw [Int.mul_comm p1 (k2 * p2)]
      _ = k1 * (k2 * (p2 * p1)) := by rw [Int.mul_assoc k2 p2 p1]
      _ = (k1 * k2) * (p2 * p1) := (Int.mul_assoc k1 k2 (p2 * p1)).symm
      _ = (k1 * k2) * (p1 * p2) := by rw [Int.mul_comm p2 p1]
  have hu13 : u * u3 = u4 := by
    rw [Int.mul_comm u u3]; dsimp only [u3, u4]; exact Int.mul_assoc u2 u u
  have hu6_eq : u6 = u4 * u2 := by
    dsimp only [u6, u3, u4]; exact m2 u2 u2 u u
  have hu26 : u2 * u6 = u8 := by
    rw [hu6_eq, Int.mul_comm u2 (u4 * u2), Int.mul_assoc u4 u2 u2]
  have hu48 : u4 * u8 = u12 := by
    dsimp only [u12]; rw [hu6_eq, m2 u4 u4 u2 u2, Int.mul_comm u4 u8]; rfl
  have hu246 : u2 * u4 * u6 = u12 := by
    dsimp only [u12]; rw [Int.mul_comm u2 u4, ← hu6_eq]
  have hu444 : u4 * u4 * u4 = u12 := by
    rw [Int.mul_comm (u4 * u4) u4]; exact hu48
  have hb2' : b2' = u2 * b2 := by
    have e1 : (u * a1) * (u * a1) = u2 * (a1 * a1) := m2 u u a1 a1
    have e2 : 4 * (u2 * a2) = u2 * (4 * a2) := by
      rw [← Int.mul_assoc 4 u2 a2, Int.mul_comm 4 u2, Int.mul_assoc u2 4 a2]
    dsimp only [b2', b2]; rw [e1, e2, ← Int.mul_add]
  have hb4' : b4' = u4 * b4 := by
    have e1 : 2 * (u4 * a4) = u4 * (2 * a4) := by
      rw [← Int.mul_assoc 2 u4 a4, Int.mul_comm 2 u4, Int.mul_assoc u4 2 a4]
    have e2 : (u * a1) * (u3 * a3) = u4 * (a1 * a3) := by rw [m2 u u3 a1 a3, hu13]
    dsimp only [b4', b4]; rw [e1, e2, ← Int.mul_add]
  have hb6' : b6' = u6 * b6 := by
    have e1 : (u3 * a3) * (u3 * a3) = u6 * (a3 * a3) := m2 u3 u3 a3 a3
    have e2 : 4 * (u6 * a6) = u6 * (4 * a6) := by
      rw [← Int.mul_assoc 4 u6 a6, Int.mul_comm 4 u6, Int.mul_assoc u6 4 a6]
    dsimp only [b6', b6]; rw [e1, e2, ← Int.mul_add]
  have hb8' : b8' = u8 * b8 := by
    have e1 : (u * a1) * (u * a1) * (u6 * a6) = u8 * (a1 * a1 * a6) := by
      rw [m2 u u a1 a1, m2 (u * u) u6 (a1 * a1) a6, hu26]
    have e2 : 4 * (u2 * a2) * (u6 * a6) = u8 * (4 * a2 * a6) := by
      calc 4 * (u2 * a2) * (u6 * a6)
          = (u2 * (4 * a2)) * (u6 * a6) := by
            rw [← Int.mul_assoc 4 u2 a2, Int.mul_comm 4 u2, Int.mul_assoc u2 4 a2]
        _ = (u2 * u6) * ((4 * a2) * a6) := m2 u2 u6 (4 * a2) a6
        _ = u8 * (4 * a2 * a6) := by rw [hu26]
    have e3 : (u * a1) * (u3 * a3) * (u4 * a4) = u8 * (a1 * a3 * a4) := by
      rw [m2 u u3 a1 a3, hu13, m2 u4 u4 (a1 * a3) a4]
    have e4 : (u2 * a2) * (u3 * a3) * (u3 * a3) = u8 * (a2 * a3 * a3) := by
      calc (u2 * a2) * (u3 * a3) * (u3 * a3)
          = (u2 * a2) * ((u3 * a3) * (u3 * a3)) := Int.mul_assoc (u2 * a2) (u3 * a3) (u3 * a3)
        _ = (u2 * a2) * (u6 * (a3 * a3)) := by rw [m2 u3 u3 a3 a3]
        _ = (u2 * u6) * (a2 * (a3 * a3)) := m2 u2 u6 a2 (a3 * a3)
        _ = u8 * (a2 * a3 * a3) := by rw [hu26, Int.mul_assoc a2 a3 a3]
    have e5 : (u4 * a4) * (u4 * a4) = u8 * (a4 * a4) := m2 u4 u4 a4 a4
    dsimp only [b8']; rw [e1, e2, e3, e4, e5]
    simp only [b8, Int.mul_add, Int.mul_sub]
  have ht1 : 9 * (u2 * b2) * (u4 * b4) * (u6 * b6) = u12 * (9 * b2 * b4 * b6) := by
    calc 9 * (u2 * b2) * (u4 * b4) * (u6 * b6)
        = (u2 * (9 * b2)) * (u4 * b4) * (u6 * b6) := by
          rw [← Int.mul_assoc 9 u2 b2, Int.mul_comm 9 u2, Int.mul_assoc u2 9 b2]
      _ = ((u2 * u4) * ((9 * b2) * b4)) * (u6 * b6) := by rw [m2 u2 u4 (9 * b2) b4]
      _ = ((u2 * u4) * u6) * (((9 * b2) * b4) * b6) := m2 (u2 * u4) u6 (9 * b2 * b4) b6
      _ = u12 * (9 * b2 * b4 * b6) := by rw [hu246]
  have ht2 : (u2 * b2) * (u2 * b2) * (u8 * b8) = u12 * (b2 * b2 * b8) := by
    rw [m2 u2 u2 b2 b2, m2 (u2 * u2) u8 (b2 * b2) b8, hu48]
  have ht3 : 8 * (u4 * b4) * (u4 * b4) * (u4 * b4) = u12 * (8 * b4 * b4 * b4) := by
    calc 8 * (u4 * b4) * (u4 * b4) * (u4 * b4)
        = (u4 * (8 * b4)) * (u4 * b4) * (u4 * b4) := by
          rw [← Int.mul_assoc 8 u4 b4, Int.mul_comm 8 u4, Int.mul_assoc u4 8 b4]
      _ = ((u4 * u4) * ((8 * b4) * b4)) * (u4 * b4) := by rw [m2 u4 u4 (8 * b4) b4]
      _ = ((u4 * u4) * u4) * (((8 * b4) * b4) * b4) := m2 (u4 * u4) u4 (8 * b4 * b4) b4
      _ = u12 * (8 * b4 * b4 * b4) := by rw [hu444]
  have ht4 : 27 * (u6 * b6) * (u6 * b6) = u12 * (27 * b6 * b6) := by
    calc 27 * (u6 * b6) * (u6 * b6)
        = (u6 * (27 * b6)) * (u6 * b6) := by
          rw [← Int.mul_assoc 27 u6 b6, Int.mul_comm 27 u6, Int.mul_assoc u6 27 b6]
      _ = (u6 * u6) * ((27 * b6) * b6) := m2 u6 u6 (27 * b6) b6
  have htd_sc : tateDisc (weierstrassScale w u) =
      9 * b2' * b4' * b6' - b2' * b2' * b8' - 8 * b4' * b4' * b4' - 27 * b6' * b6' := by
    unfold tateDisc weierstrassScale; rfl
  have htd_w : tateDisc w =
      9 * b2 * b4 * b6 - b2 * b2 * b8 - 8 * b4 * b4 * b4 - 27 * b6 * b6 := by
    unfold tateDisc; rfl
  change tateDisc (weierstrassScale w u) = u12 * tateDisc w
  rw [htd_sc, htd_w, hb2', hb4', hb6', hb8', ht1, ht2, ht3, ht4]
  simp only [Int.mul_sub]

/-- **Universal Scaling Invariance of `cInfFromDisc` (`c∞`):** For EVERY `u ≠ 0`, `u^12 > 0`,
    so `cInfFromDisc (weierstrassScale w u) = cInfFromDisc w`. -/
theorem cInfFromDisc_weierstrassScale_invariant (w : WeierstrassModel) (u : Int) (hu : u ≠ 0) :
    cInfFromDisc (weierstrassScale w u) = cInfFromDisc w := by
  have sq_pos : ∀ z : Int, z ≠ 0 → 0 < z * z := fun z hz =>
    if hpos : 0 < z then Int.mul_pos hpos hpos
    else Int.mul_pos_of_neg_of_neg (by omega) (by omega)
  have hu2 : 0 < u * u := sq_pos u hu
  have hu3_ne : (u * u) * u ≠ 0 := fun h0 => by
    rcases Int.mul_eq_zero.mp h0 with h1 | h2
    · omega
    · exact hu h2
  have hu6 : 0 < ((u * u) * u) * ((u * u) * u) := sq_pos ((u * u) * u) hu3_ne
  have hu12 : 0 < (((u * u) * u) * ((u * u) * u)) * (((u * u) * u) * ((u * u) * u)) :=
    Int.mul_pos hu6 hu6
  have hsc := tateDisc_weierstrassScale_eq w u
  dsimp only at hsc
  unfold cInfFromDisc
  rw [hsc]
  split
  · rename_i hpos
    have hd : 0 < tateDisc w := by
      if h : 0 < tateDisc w then exact h
      else if h0 : tateDisc w = 0 then
        rw [h0, Int.mul_zero] at hpos; omega
      else
        have hneg : 0 < (((u * u) * u) * ((u * u) * u)) * (((u * u) * u) * ((u * u) * u)) * (- tateDisc w) :=
          Int.mul_pos hu12 (by omega)
        rw [Int.mul_neg] at hneg
        omega
    rw [if_pos hd]
  · rename_i hnpos
    have hnd : ¬ (0 < tateDisc w) := fun hd => hnpos (Int.mul_pos hu12 hd)
    rw [if_neg hnd]

/-- **Full Weierstrass Isomorphism Invariance of `cInfFromDisc` (`c∞`):**
    Combines `weierstrassShift` and `weierstrassScale` to prove `c∞` is invariant under
    ALL affine Weierstrass isomorphisms `(u, r, s, t) ∈ (ℤ \ {0}) × ℤ³` (Silverman AEC III.1). -/
theorem cInfFromDisc_weierstrassIso_invariant (w : WeierstrassModel) (u r s t : Int) (hu : u ≠ 0) :
    cInfFromDisc (weierstrassScale (weierstrassShift w r s t) u) = cInfFromDisc w := by
  rw [cInfFromDisc_weierstrassScale_invariant (weierstrassShift w r s t) u hu]
  exact cInfFromDisc_weierstrassShift_invariant w r s t


#print axioms cInfFromDisc_sound
#print axioms certV2_provenance_implies_prime_good_red
#print axioms strong_bsd_provenance_rejects_singular
#print axioms strong_bsd_provenance_non_vacuous
#print axioms arch_flagship_cInf_matches_tateDisc
#print axioms arch_all9_cInf_matches_tateDisc
#print axioms general_weierstrass_good_red_nonsingular
#print axioms general_weierstrass_prime_ge5_nonsingular
#print axioms certV2_provenance_implies_smooth_mod_p
#print axioms tateDisc_c4_c6_eq
#print axioms tateDisc_weierstrassShift_invariant
#print axioms cInfFromDisc_weierstrassShift_invariant
#print axioms tateDisc_weierstrassScale_eq
#print axioms cInfFromDisc_weierstrassScale_invariant
#print axioms cInfFromDisc_weierstrassIso_invariant
end BSDCertStatements
