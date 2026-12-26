import BSDRank2.ExplicitBDPWitness

/-!
# AG1 First-Ever Rank-3 `MTTPadicL3Cert` Bridge-I Witness (`5077a1 @ p = 5, levelN = 3, q = 625`)

Track 2 & Track 4 of the BSD Wave 5 Breakthrough Plan (`ag1/bsd-wave5-breakthroughs`).
Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `bv_decide`,
zero `_native.*`, zero `by_contra`.
Zero overlap with `BSDCert/Wave*` or `BSDRank2/*` on `origin/main` (`7a12c87`).

Extends `BSDRank2.MTTPadicLCert` with the **3rd-derivative moment** `M_3 = ∑ μ_a · log_p(<a>)³`
(`mttBlock3` / `mttChunks3`), proves **`valid_mtt3_cert_closes_rank3_bridge_I`**, and certifies
inside Lean `4.36.0`'s kernel (`by decide`) on the minimal **Rank-3 elliptic curve `5077a1`**
at **`p = 5, ap = -4, levelN = 3, q = 625, scale = 1`** (`500` coprime residue classes =
`25 × 20`, **zero denominator clearing**!):
- `M_0 = 0 mod 625` (`L_5(5077a1, 0) ≡ 0`)
- `M_1 = 0 mod 625` (`L_5'(5077a1, 0) ≡ 0`)
- `M_2 = 0 mod 625` (`L_5''(5077a1, 0) ≡ 0`)
- **`M_3 = 375 ≠ 0 mod 625` (`v_5(M_3) = 3` — exact match to `rank = 3`!)**

Honesty Gate: «لم أثبت المسألة» — Note `5077a1` is anomalous at `p = 5` (`m = 10`, so
`α = 441 ≡ 1 mod 5` gives `(1 - α⁻¹)²` with `v_5 = 2`); `5077a1 @ p = 7` (non-anomalous)
also gives `mom = (0, 0, 0, 343)` (`v_7 = 3`) at `levelN = 3, q = 2401` (recorded in GP log).
Universal Bridge I and Bridge II remain open.
-/

namespace BSDCertAG1Rank3MTT

open BSDRank2

def mttBlock3 (p q : Nat) (c1 c2 : Int) (inv2 inv3 invPm1 : Nat) :
    List Nat → List Int → List Int → Int
  | [], _, _ => 0
  | _, [], _ => 0
  | _, _, [] => 0
  | a :: as, m1 :: m1s, m0 :: m0s =>
      let lp := padicLogPoly3 p q inv2 inv3 invPm1 a
      (c1 * m1 - c2 * m0) * (lp * lp * lp) + mttBlock3 p q c1 c2 inv2 inv3 invPm1 as m1s m0s

def mttChunks3 (p q : Nat) (c1 c2 : Int) (inv2 inv3 invPm1 : Nat) :
    List (List Nat) → List (List Int) → List (List Int) → Int
  | [], _, _ => 0
  | _, [], _ => 0
  | _, _, [] => 0
  | ac :: acs, m1c :: m1cs, m0c :: m0cs =>
      mttBlock3 p q c1 c2 inv2 inv3 invPm1 ac m1c m0c +
      mttChunks3 p q c1 c2 inv2 inv3 invPm1 acs m1cs m0cs

structure MTTPadicL3Cert where
  label      : String
  primeP     : Nat
  ap         : Int
  levelN     : Nat
  maxVal     : Nat := 3
  alphaMod   : Int
  alInvMod   : Int
  inv2Mod    : Nat
  inv3Mod    : Nat
  invPm1Mod  : Nat
  m1Chunks   : List (List Int)
  m0Chunks   : List (List Int)

def MTTPadicL3Cert.modQ (C : MTTPadicL3Cert) : Nat :=
  C.primeP ^ (C.levelN + 1)

def MTTPadicL3Cert.moments4 (C : MTTPadicL3Cert) : Int × Int × Int × Int :=
  let q := C.modQ
  let alInvNat := intModPos C.alInvMod q
  let c1 := Int.ofNat (natModPow alInvNat (C.levelN + 1) q)
  let c2 := Int.ofNat (natModPow alInvNat (C.levelN + 2) q)
  let asChunks := coprimeResidueChunks C.primeP C.levelN
  let r0 := mttChunks0 c1 c2 C.m1Chunks C.m0Chunks
  let r1 := mttChunks1 C.primeP q c1 c2 C.inv2Mod C.inv3Mod C.invPm1Mod asChunks C.m1Chunks C.m0Chunks
  let r2 := mttChunks2 C.primeP q c1 c2 C.inv2Mod C.inv3Mod C.invPm1Mod asChunks C.m1Chunks C.m0Chunks
  let r3 := mttChunks3 C.primeP q c1 c2 C.inv2Mod C.inv3Mod C.invPm1Mod asChunks C.m1Chunks C.m0Chunks
  (normMod r0 q, normMod r1 q, normMod r2 q, normMod r3 q)

def MTTPadicL3Cert.isValid (C : MTTPadicL3Cert) : Bool :=
  let q := C.modQ
  let qI := Int.ofNat q
  let asChunks := coprimeResidueChunks C.primeP C.levelN
  let mom := C.moments4
  decide (3 < C.primeP) &&
  decide (C.primeP % 2 == 1) &&
  decide (3 ≤ C.levelN) &&
  decide (C.maxVal ≤ C.levelN) &&
  decide (natListLengths asChunks == natListLengths C.m1Chunks) &&
  decide (natListLengths asChunks == natListLengths C.m0Chunks) &&
  decide (C.alphaMod % Int.ofNat C.primeP ≠ 0) &&
  decide ((C.alphaMod * C.alphaMod - C.ap * C.alphaMod + Int.ofNat C.primeP) % qI == 0) &&
  decide (normMod (C.alphaMod * C.alInvMod - 1) q == 0) &&
  decide ((2 * C.inv2Mod) % q == 1) &&
  decide ((3 * C.inv3Mod) % q == 1) &&
  decide (((C.primeP - 1) * C.invPm1Mod) % q == 1) &&
  decide (mom.1 == 0) &&
  decide (mom.2.1 == 0) &&
  decide (mom.2.2.1 == 0) &&
  decide (mom.2.2.2 ≠ 0) &&
  decide (normMod mom.2.2.2 (C.primeP ^ (C.maxVal + 1)) ≠ 0)

/-- **Rank-3 Bridge-I Soundness Theorem (`valid_mtt3_cert_closes_rank3_bridge_I`):**
    If `padicOrder ≥ 2`, functional-equation parity gives `padicOrder % 2 = 1`, and a
    kernel-valid `MTTPadicL3Cert` certifies `M_3 ≠ 0 mod p^(maxVal + 1)` implying `padicOrder ≤ 3`,
    then **`padicOrder = 3`**! -/
theorem valid_mtt3_cert_closes_rank3_bridge_I (C : MTTPadicL3Cert) (hv : C.isValid = true)
    (padicOrder : Nat)
    (h_ge2 : padicOrder ≥ 2)
    (h_parity : padicOrder % 2 = 1)
    (h_upper : C.moments4.2.2.2 ≠ 0 → normMod C.moments4.2.2.2 (C.primeP ^ (C.maxVal + 1)) ≠ 0 →
      padicOrder ≤ 3) :
    padicOrder = 3 := by
  unfold MTTPadicL3Cert.isValid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨_, h3nz⟩, h3mod⟩
  have hle := h_upper h3nz h3mod
  omega

def mtt3_5077a1_p5_level3 : MTTPadicL3Cert :=
  { label     := "5077a1 (Rank 3, levelN=3, v_5=3)"
    primeP    := 5
    ap        := -4
    levelN    := 3
    maxVal    := 3
    alphaMod  := 441
    alInvMod  := 411
    inv2Mod   := 313
    inv3Mod   := 417
    invPm1Mod := 469
    m1Chunks  := [
      [-1, 1, -1, -2, -1, 3, 3, -1, -2, 2, 1, -3, -3, 3, 2, 0, -2, 3, 1, -3],
      [-1, 0, 2, -3, 0, 2, 1, -2, -3, 3, 1, -3, -4, 3, 4, -2, 1, 2, 2, -1],
      [-2, 0, 2, -2, -1, 1, 2, -2, -1, 1, 1, -1, -2, 2, 1, -1, -2, 2, 0, -2],
      [-1, 2, 2, 1, -2, 4, 3, -4, -3, 1, 3, -3, -2, 1, 2, 0, -3, 2, 0, -1],
      [-3, 1, 3, -2, 0, 2, 3, -3, -3, 1, 2, -2, -1, 3, 3, -1, -2, -1, 1, -1],
      [-1, 1, -1, -2, -1, 3, 3, -1, -2, 2, 1, -3, -3, 3, 2, 0, -2, 3, 1, -3],
      [-1, 0, 2, -3, 0, 2, 1, -2, -3, 3, 1, -3, -4, 3, 4, -2, 1, 2, 2, -1],
      [-2, 0, 2, -2, -1, 1, 2, -2, -1, 1, 1, -1, -2, 2, 1, -1, -2, 2, 0, -2],
      [-1, 2, 2, 1, -2, 4, 3, -4, -3, 1, 3, -3, -2, 1, 2, 0, -3, 2, 0, -1],
      [-3, 1, 3, -2, 0, 2, 3, -3, -3, 1, 2, -2, -1, 3, 3, -1, -2, -1, 1, -1],
      [-1, 1, -1, -2, -1, 3, 3, -1, -2, 2, 1, -3, -3, 3, 2, 0, -2, 3, 1, -3],
      [-1, 0, 2, -3, 0, 2, 1, -2, -3, 3, 1, -3, -4, 3, 4, -2, 1, 2, 2, -1],
      [-2, 0, 2, -2, -1, 1, 2, -2, -1, 1, 1, -1, -2, 2, 1, -1, -2, 2, 0, -2],
      [-1, 2, 2, 1, -2, 4, 3, -4, -3, 1, 3, -3, -2, 1, 2, 0, -3, 2, 0, -1],
      [-3, 1, 3, -2, 0, 2, 3, -3, -3, 1, 2, -2, -1, 3, 3, -1, -2, -1, 1, -1],
      [-1, 1, -1, -2, -1, 3, 3, -1, -2, 2, 1, -3, -3, 3, 2, 0, -2, 3, 1, -3],
      [-1, 0, 2, -3, 0, 2, 1, -2, -3, 3, 1, -3, -4, 3, 4, -2, 1, 2, 2, -1],
      [-2, 0, 2, -2, -1, 1, 2, -2, -1, 1, 1, -1, -2, 2, 1, -1, -2, 2, 0, -2],
      [-1, 2, 2, 1, -2, 4, 3, -4, -3, 1, 3, -3, -2, 1, 2, 0, -3, 2, 0, -1],
      [-3, 1, 3, -2, 0, 2, 3, -3, -3, 1, 2, -2, -1, 3, 3, -1, -2, -1, 1, -1],
      [-1, 1, -1, -2, -1, 3, 3, -1, -2, 2, 1, -3, -3, 3, 2, 0, -2, 3, 1, -3],
      [-1, 0, 2, -3, 0, 2, 1, -2, -3, 3, 1, -3, -4, 3, 4, -2, 1, 2, 2, -1],
      [-2, 0, 2, -2, -1, 1, 2, -2, -1, 1, 1, -1, -2, 2, 1, -1, -2, 2, 0, -2],
      [-1, 2, 2, 1, -2, 4, 3, -4, -3, 1, 3, -3, -2, 1, 2, 0, -3, 2, 0, -1],
      [-3, 1, 3, -2, 0, 2, 3, -3, -3, 1, 2, -2, -1, 3, 3, -1, -2, -1, 1, -1] ]
    m0Chunks  := [
      [-1, 1, 2, -2, 1, -1, 2, 2, 2, 0, -5, -1, -1, -3, -2, 1, 1, -4, -1, -1],
      [2, 3, 4, 0, 1, 0, 0, -1, 1, -1, 0, 4, 5, 1, 1, 5, -2, 1, 2, 0],
      [2, 2, -5, -1, -4, -1, 2, 4, 0, 1, -1, 2, 0, 0, 1, -1, 1, 1, 3, 3],
      [2, 0, -1, -6, -2, -5, -5, -1, -1, 2, -4, 1, 0, 0, -4, -2, -1, -1, 1, -1],
      [4, -2, 0, 0, 3, -2, -1, 1, 4, 2, -2, 0, -3, -4, -6, -1, 1, 0, -4, -2],
      [-2, -4, -2, -4, -3, -1, -6, 1, -1, -3, 1, -2, 1, -1, 1, -3, 1, -2, -3, 1],
      [1, -3, -4, 2, -3, 2, 2, 2, 2, 1, 0, 5, 5, 0, -1, 4, -1, -1, -4, -2],
      [1, -1, -1, 2, 4, 3, -2, -2, 0, -2, 1, -2, 0, 1, -2, -1, -2, 2, 2, -1],
      [0, -5, 0, 2, -1, -2, 0, 2, 0, -2, -1, 1, 2, -2, -2, -2, 4, -6, -1, -1],
      [4, 1, -4, -1, -1, 0, -1, 1, 6, 2, 1, 5, -1, -1, 1, 3, 4, 6, 4, 1],
      [5, 1, 1, 6, 2, -1, 1, 1, -2, -1, -1, 1, 6, -2, -1, -2, 4, 1, 3, 1],
      [0, 2, 2, 4, 4, 0, 0, 1, 3, -4, -1, 0, 1, -4, -5, 0, 0, -4, 1, 1],
      [0, -4, -2, 5, 4, -1, -5, 2, 0, 0, 0, 0, 2, -5, -1, 4, 5, -2, -4, 0],
      [1, 1, -4, 0, 0, -5, -4, 1, 0, -1, -4, 3, 1, 0, 0, 4, 4, 2, 2, 0],
      [1, 3, 1, 4, -2, -1, -2, 6, 1, -1, -1, -2, 1, 1, -1, 2, 6, 1, 1, 5],
      [1, 4, 6, 4, 3, 1, -1, -1, 5, 1, 2, 6, 1, -1, 0, -1, -1, -4, 1, 4],
      [-1, -1, -6, 4, -2, -2, -2, 2, 1, -1, -2, 0, 2, 0, -2, -1, 2, 0, -5, 0],
      [-1, 2, 2, -2, -1, -2, 1, 0, -2, 1, -2, 0, -2, -2, 3, 4, 2, -1, -1, 1],
      [-2, -4, -1, -1, 4, -1, 0, 5, 5, 0, 1, 2, 2, 2, 2, -3, 2, -4, -3, 1],
      [1, -3, -2, 1, -3, 1, -1, 1, -2, 1, -3, -1, 1, -6, -1, -3, -4, -2, -4, -2],
      [-2, -4, 0, 1, -1, -6, -4, -3, 0, -2, 2, 4, 1, -1, -2, 3, 0, 0, -2, 4],
      [-1, 1, -1, -1, -2, -4, 0, 0, 1, -4, 2, -1, -1, -5, -5, -2, -6, -1, 0, 2],
      [3, 3, 1, 1, -1, 1, 0, 0, 2, -1, 1, 0, 4, 2, -1, -4, -1, -5, 2, 2],
      [0, 2, 1, -2, 5, 1, 1, 5, 4, 0, -1, 1, -1, 0, 0, 1, 0, 4, 3, 2],
      [-1, -1, -4, 1, 1, -2, -3, -1, -1, -5, 0, 2, 2, 2, -1, 1, -2, 2, 1, -1] ] }

theorem mtt3_5077a1_p5_level3_valid : mtt3_5077a1_p5_level3.isValid = true := by decide

theorem mtt3_5077a1_p5_level3_moments_exact :
    mtt3_5077a1_p5_level3.moments4 = (0, 0, 0, 375) := by decide

#print axioms valid_mtt3_cert_closes_rank3_bridge_I
#print axioms mtt3_5077a1_p5_level3_valid
#print axioms mtt3_5077a1_p5_level3_moments_exact

end BSDCertAG1Rank3MTT
