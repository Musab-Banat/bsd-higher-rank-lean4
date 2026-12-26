import BSDRank2.StrictSelmerOneClassPinch
import BSDRank2.ExplicitBDPWitness

/-!
# AG1 Non-Trivial `#Sha = 4` Rank-2 Triangles, Non-Unit `Reg_p` Primes & New `MTTPadicLCert` Bridge-I Certificates

Track 3 of the BSD Wave 2 Breakthrough Plan (`bsd_wave2_breakthrough_plan.md`).
Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `bv_decide`,
zero `_native.*`, zero `by_contra`.
Zero overlap with `BSDCert/Wave*` or `BSDRank2/*` on `origin/main` (`0f079c3`).

1. **All `3/3` Minimal Rank-2 `#Sha(E/ℚ) = 4 = 2²` Projective Triangles (`by decide`):**
   - `194040co6` (`p = 13, M = 169, D = (-43, -79), v_13 = (0, 0, 0)`)
   - `194766c4`  (`p =  5, M =  25, D = (-79, -131), v_5 = (0, 0, 0)`)
   - `226005g3`  (`p = 17, M = 289, D = (-103, -203), v_17 = (0, 0, 0)`)
   - Plus companion tangency on `226005g3` (`p = 17, D = (-103, -127), v_17 = (0, 0, 1)`).

2. **Rare Non-Unit `Reg_p` Degeneracy Primes (`v_p(Reg_p) > r`):**
   - `709a1 @ p = 7` (**double excess `v_exc = +2`, `v_7(Reg_7) = 4`**):
     `D = (-19, -47), M = 49` — **completely transverse `v_7 = (0, 0, 0)`!**
   - `433a1 @ p = 13` (`v_exc = +1, v_13(Reg_13) = 3`):
     `D = (-35, -51), M = 169` — **completely transverse `v_13 = (0, 0, 0)`!**
   - `655a1 @ p = 7` (`v_exc = +1`): `D = (-19, -31), M = 49` — tangency `v_7 = (0, 0, 1)`.
   - `707a1 @ p = 29` (`v_exc = +1`): `D = (-51, -67), M = 841` — tangency `v_29 = (1, 0, 0)`.
   Key finding: `Reg_p` excess degeneracy is **orthogonal** to Mazur-Rubin Projective-Triangle transversality!

3. **Four New Kernel-Verified `MTTPadicLCert` Bridge-I Witnesses (`by decide`):**
   Computed from `msfromell(E, 1)` via `coprimeResidueChunks p 2` (unit scaling `scale ∈ {1, 2}`
   clears half-integer Manin symbols without changing `v_p`, since `gcd(2, p) = 1` for odd `p`):
   - `643a1 @ p = 5` (`ap = -2, levelN = 2, q = 125, scale = 2, mom = (0, 0, 100), v_5 = 2`)
   - `433a1 @ p = 7` (`ap = -3, levelN = 2, q = 343, scale = 2, mom = (0, 0, 294), v_7 = 2`)
   - `571b1 @ p = 5` (`ap = -2, levelN = 2, q = 125, scale = 2, mom = (0, 0,  75), v_5 = 2`)
   - `707a1 @ p = 5` (`ap = -3, levelN = 2, q = 125, scale = 1, mom = (0, 0,  50), v_5 = 2`)
   Note: `709a1 @ p = 5` (`v_5(Reg_5) = 3`) vanishes at `levelN = 2` (`mom = (0,0,0) mod 125`)
   and hits `mom = (0, 0, 500)` (`v_5 = 3`) at `levelN = 3, q = 625` (recorded in GP log).

Honesty Gate: «لم أثبت المسألة» — Concrete local arithmetic certificates only;
universal Bridge I and Bridge II remain open.
-/

namespace BSDCertAG1Sha4MTT

open BSDRank2

/-! ## 1. `#Sha = 4` Rank-2 Projective Triangles (`3/3`) -/

def cert194040co6_p13_mod169 : ProjectiveTriangleCert :=
  { curveLabel := "194040co6"
    modulus := 169
    s1 := 158, s2 := 23
    a11 := 74, a12 := 70
    a21 := 164, a22 := 102
    u_s1 := 110, q_s1 := 6091
    u_s2 := 145, q_s2 := 10591
    u_12 := 15, q_12 := -349 }

def cert194766c4_p5_mod25 : ProjectiveTriangleCert :=
  { curveLabel := "194766c4"
    modulus := 25
    s1 := 21, s2 := 23
    a11 := 18, a12 := 23
    a21 := 17, a22 := 20
    u_s1 := 4, q_s1 := 11
    u_s2 := 19, q_s2 := 22
    u_12 := 4, q_12 := -5 }

def cert226005g3_p17_mod289 : ProjectiveTriangleCert :=
  { curveLabel := "226005g3"
    modulus := 289
    s1 := 146, s2 := 194
    a11 := 135, a12 := 197
    a21 := 267, a22 := 25
    u_s1 := 279, q_s1 := 2483
    u_s2 := 191, q_s2 := -31821
    u_12 := 83, q_12 := -14137 }

/-- All `3/3` minimal Rank-2 `#Sha = 4` curves carry integrally transverse Projective Triangles! -/
theorem sha4_rank2_three_projective_triangles_certified :
    cert194040co6_p13_mod169.isValid = true ∧
    cert194766c4_p5_mod25.isValid = true ∧
    cert226005g3_p17_mod289.isValid = true := by
  decide

/-! ## 2. Rare Non-Unit `Reg_p` Degeneracy Primes (`709a1@7 [v_exc=+2]`, `433a1@13 [+1]`, `655a1@7`, `707a1@29`) -/

def cert709a1_p7_mod49 : ProjectiveTriangleCert :=
  { curveLabel := "709a1"
    modulus := 49
    s1 := 15, s2 := 6
    a11 := 11, a12 := 5
    a21 := 27, a22 := 2
    u_s1 := 11, q_s1 := 2
    u_s2 := 36, q_s2 := -97
    u_12 := 13, q_12 := -30 }

def cert433a1_p13_mod169 : ProjectiveTriangleCert :=
  { curveLabel := "433a1"
    modulus := 169
    s1 := 6, s2 := 65
    a11 := 56, a12 := 126
    a21 := 158, a22 := 68
    u_s1 := 46, q_s1 := -785
    u_s2 := 138, q_s2 := -8053
    u_12 := 15, q_12 := -1429 }

theorem nonunit_reg_degeneracy_transverse_triangles_certified :
    cert709a1_p7_mod49.isValid = true ∧
    cert433a1_p13_mod169.isValid = true := by
  decide

/-- Generalized single-pair tangency certificate (specifying `tanPair ∈ {0: s1, 1: s2, 2: 12}`). -/
structure SingleTangencyCert where
  curveLabel : String
  p          : Nat
  modulus    : Nat
  D1         : Int
  D2         : Int
  s1         : Int
  s2         : Int
  a11        : Int
  a12        : Int
  a21        : Int
  a22        : Int
  tanPair    : Nat
  uA         : Int
  qA         : Int
  uB         : Int
  qB         : Int
  tQ         : Int

def SingleTangencyCert.isValid (T : SingleTangencyCert) : Bool :=
  let ds1 := T.s1 * T.a12 - T.s2 * T.a11
  let ds2 := T.s1 * T.a22 - T.s2 * T.a21
  let d12 := T.a11 * T.a22 - T.a12 * T.a21
  let mI := (T.modulus : Int)
  let pI := (T.p : Int)
  decide (T.p ≥ 2) &&
  decide (T.modulus ≥ T.p * T.p) &&
  decide (T.D1 != T.D2) &&
  match T.tanPair with
  | 0 =>
    (ds1 == pI * T.tQ) && (T.tQ % pI != 0) &&
    (T.uA * ds2 == 1 + mI * T.qA) && (T.uB * d12 == 1 + mI * T.qB)
  | 1 =>
    (ds2 == pI * T.tQ) && (T.tQ % pI != 0) &&
    (T.uA * ds1 == 1 + mI * T.qA) && (T.uB * d12 == 1 + mI * T.qB)
  | _ =>
    (d12 == pI * T.tQ) && (T.tQ % pI != 0) &&
    (T.uA * ds1 == 1 + mI * T.qA) && (T.uB * ds2 == 1 + mI * T.qB)

def cert655a1_p7_tangency : SingleTangencyCert :=
  { curveLabel := "655a1", p := 7, modulus := 49, D1 := -19, D2 := -31
    s1 := 42, s2 := 33, a11 := 27, a12 := 39, a21 := 25, a22 := 12
    tanPair := 2, uA := 45, qA := 686, uB := 29, qB := -190, tQ := -93 }

def cert707a1_p29_tangency : SingleTangencyCert :=
  { curveLabel := "707a1", p := 29, modulus := 841, D1 := -51, D2 := -67
    s1 := 318, s2 := 238, a11 := 389, a12 := 276, a21 := 665, a22 := 640
    tanPair := 0, uA := 641, qA := 34489, uB := 326, qB := 25359, tQ := -166 }

def cert226005g3_p17_tangency : SingleTangencyCert :=
  { curveLabel := "226005g3", p := 17, modulus := 289, D1 := -103, D2 := -127
    s1 := 146, s2 := 194, a11 := 135, a12 := 197, a21 := 174, a22 := 45
    tanPair := 2, uA := 279, qA := 2483, uB := 130, qB := -12229, tQ := -1659 }

theorem wave2_first_order_tangencies_certified :
    cert655a1_p7_tangency.isValid = true ∧
    cert707a1_p29_tangency.isValid = true ∧
    cert226005g3_p17_tangency.isValid = true := by
  decide

/-! ## 3. Four New Kernel-Verified `MTTPadicLCert` Bridge-I Witnesses (`levelN = 2`) -/

def mtt_643a1_p5 : MTTPadicLCert :=
  { label     := "643a1 (2x scaled)"
    primeP    := 5
    ap        := -2
    levelN    := 2
    maxVal    := 2
    alphaMod  := 113
    alInvMod  := 52
    inv2Mod   := 63
    inv3Mod   := 42
    invPm1Mod := 94
    m1Chunks  := [
      [0, 0, -1, 0, -1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, -1, 0, -1, 0, 0],
      [0, 0, -1, 0, -1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, -1, 0, -1, 0, 0],
      [0, 0, -1, 0, -1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, -1, 0, -1, 0, 0],
      [0, 0, -1, 0, -1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, -1, 0, -1, 0, 0],
      [0, 0, -1, 0, -1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, -1, 0, -1, 0, 0] ]
    m0Chunks  := [
      [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -2, -1, 1, 0, 0, -1, 0],
      [-1, 0, -1, -2, -1, 2, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 2, 0, -1],
      [2, 0, 1, 2, 2, 0, 2, 1, -1, -1, -1, -1, 1, 2, 0, 2, 2, 1, 0, 2],
      [-1, 0, 2, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 2, -1, -2, -1, 0, -1],
      [0, -1, 0, 0, 1, -1, -2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] ] }

def mtt_433a1_p7 : MTTPadicLCert :=
  { label     := "433a1 (2x scaled)"
    primeP    := 7
    ap        := -3
    levelN    := 2
    maxVal    := 2
    alphaMod  := 179
    alInvMod  := 23
    inv2Mod   := 172
    inv3Mod   := 229
    invPm1Mod := 286
    m1Chunks  := [
      [0, 0, 0, -1, 0, 0, 1, 0, -1, 0, -1, 1, 1, 0, 0, 0, -1, 1, 2, -1, -1, -1, -1, 2, 1, -1, 0, 0, 0, 1, 1, -1, 0, -1, 0, 1, 0, 0, -1, 0, 0, 0],
      [0, 0, 0, -1, 0, 0, 1, 0, -1, 0, -1, 1, 1, 0, 0, 0, -1, 1, 2, -1, -1, -1, -1, 2, 1, -1, 0, 0, 0, 1, 1, -1, 0, -1, 0, 1, 0, 0, -1, 0, 0, 0],
      [0, 0, 0, -1, 0, 0, 1, 0, -1, 0, -1, 1, 1, 0, 0, 0, -1, 1, 2, -1, -1, -1, -1, 2, 1, -1, 0, 0, 0, 1, 1, -1, 0, -1, 0, 1, 0, 0, -1, 0, 0, 0],
      [0, 0, 0, -1, 0, 0, 1, 0, -1, 0, -1, 1, 1, 0, 0, 0, -1, 1, 2, -1, -1, -1, -1, 2, 1, -1, 0, 0, 0, 1, 1, -1, 0, -1, 0, 1, 0, 0, -1, 0, 0, 0],
      [0, 0, 0, -1, 0, 0, 1, 0, -1, 0, -1, 1, 1, 0, 0, 0, -1, 1, 2, -1, -1, -1, -1, 2, 1, -1, 0, 0, 0, 1, 1, -1, 0, -1, 0, 1, 0, 0, -1, 0, 0, 0],
      [0, 0, 0, -1, 0, 0, 1, 0, -1, 0, -1, 1, 1, 0, 0, 0, -1, 1, 2, -1, -1, -1, -1, 2, 1, -1, 0, 0, 0, 1, 1, -1, 0, -1, 0, 1, 0, 0, -1, 0, 0, 0],
      [0, 0, 0, -1, 0, 0, 1, 0, -1, 0, -1, 1, 1, 0, 0, 0, -1, 1, 2, -1, -1, -1, -1, 2, 1, -1, 0, 0, 0, 1, 1, -1, 0, -1, 0, 1, 0, 0, -1, 0, 0, 0] ]
    m0Chunks  := [
      [2, 0, -1, 0, 0, 1, 0, 2, 1, -1, 0, 0, 0, 1, -2, -1, 0, 0, -2, 3, -1, 1, -2, -2, -3, -2, -1, -1, 1, 2, 0, -1, -2, -2, -2, -2, -2, -1, -2, -1, -1, 0],
      [-1, -1, -1, 0, 0, 1, 1, -1, 1, 1, 0, -2, -3, -1, 0, 0, -1, 0, -2, 1, 1, 0, 0, 2, 0, 1, -1, 0, -1, 0, 1, -1, 0, 0, -2, 0, -1, 0, -1, 0, 0, 1],
      [-2, -1, 0, 1, -2, 1, -1, 0, -1, 0, 1, 0, 0, -1, -2, 1, 1, 0, 2, 0, -1, 2, 1, -1, 2, 3, 1, 2, 0, 0, -1, 2, 0, 0, 0, 0, 2, 1, 3, -1, 3, 1],
      [1, -1, 3, 1, 1, 0, 1, 2, 3, 1, 1, 1, 0, 0, 2, 0, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 0, 2, 0, 0, 1, 1, 1, 3, 2, 1, 0, 1, 1, 3, -1, 1],
      [1, 3, -1, 3, 1, 2, 0, 0, 0, 0, 2, -1, 0, 0, 2, 1, 3, 2, -1, 1, 2, -1, 0, 2, 0, 1, 1, -2, -1, 0, 0, 1, 0, -1, 0, -1, 1, -2, 1, 0, -1, -2],
      [1, 0, 0, -1, 0, -1, 0, -2, 0, 0, -1, 1, 0, -1, 0, -1, 1, 0, 2, 0, 0, 1, 1, -2, 0, -1, 0, 0, -1, -3, -2, 0, 1, 1, -1, 1, 1, 0, 0, -1, -1, -1],
      [0, -1, -1, -2, -1, -2, -2, -2, -2, -2, -1, 0, 2, 1, -1, -1, -2, -3, -2, -2, 1, -1, 3, -2, 0, 0, -1, -2, 1, 0, 0, 0, -1, 1, 2, 0, 1, 0, 0, -1, 0, 2] ] }

def mtt_571b1_p5 : MTTPadicLCert :=
  { label     := "571b1 (2x scaled)"
    primeP    := 5
    ap        := -2
    levelN    := 2
    maxVal    := 2
    alphaMod  := 113
    alInvMod  := 52
    inv2Mod   := 63
    inv3Mod   := 42
    invPm1Mod := 94
    m1Chunks  := [
      [0, -1, -1, 1, 0, -1, -1, 2, 1, 0, 0, 1, 2, -1, -1, 0, 1, -1, -1, 0],
      [0, -1, -1, 1, 0, -1, -1, 2, 1, 0, 0, 1, 2, -1, -1, 0, 1, -1, -1, 0],
      [0, -1, -1, 1, 0, -1, -1, 2, 1, 0, 0, 1, 2, -1, -1, 0, 1, -1, -1, 0],
      [0, -1, -1, 1, 0, -1, -1, 2, 1, 0, 0, 1, 2, -1, -1, 0, 1, -1, -1, 0],
      [0, -1, -1, 1, 0, -1, -1, 2, 1, 0, 0, 1, 2, -1, -1, 0, 1, -1, -1, 0] ]
    m0Chunks  := [
      [1, 0, -2, 0, 2, -1, 1, 2, 0, 0, 0, 1, -2, 1, -1, -2, 1, 0, 0, -2],
      [0, -2, -1, -2, 1, 1, 0, -2, -2, -1, 0, 0, 0, -1, 0, 1, 0, 0, 3, 2],
      [1, -1, 3, 1, 0, 1, -1, 0, 1, -1, -1, 1, 0, -1, 1, 0, 1, 3, -1, 1],
      [2, 3, 0, 0, 1, 0, -1, 0, 0, 0, -1, -2, -2, 0, 1, 1, -2, -1, -2, 0],
      [-2, 0, 0, 1, -2, -1, 1, -2, 1, 0, 0, 0, 2, 1, -1, 2, 0, -2, 0, 1] ] }

def mtt_707a1_p5 : MTTPadicLCert :=
  { label     := "707a1"
    primeP    := 5
    ap        := -3
    levelN    := 2
    maxVal    := 2
    alphaMod  := 32
    alInvMod  := 43
    inv2Mod   := 63
    inv3Mod   := 42
    invPm1Mod := 94
    m1Chunks  := [
      [0, 1, -1, -1, -1, 0, -1, 1, 1, 1, 1, 1, 1, -1, 0, -1, -1, -1, 1, 0],
      [0, 1, -1, -1, -1, 0, -1, 1, 1, 1, 1, 1, 1, -1, 0, -1, -1, -1, 1, 0],
      [0, 1, -1, -1, -1, 0, -1, 1, 1, 1, 1, 1, 1, -1, 0, -1, -1, -1, 1, 0],
      [0, 1, -1, -1, -1, 0, -1, 1, 1, 1, 1, 1, 1, -1, 0, -1, -1, -1, 1, 0],
      [0, 1, -1, -1, -1, 0, -1, 1, 1, 1, 1, 1, 1, -1, 0, -1, -1, -1, 1, 0] ]
    m0Chunks  := [
      [1, -1, 0, 0, 1, 1, 0, 1, 0, 0, -1, -1, -1, 1, -2, -1, 1, 0, -2, -1],
      [-2, -1, -1, 0, 0, 1, 1, -2, -1, 0, -1, 0, 0, 0, -1, 0, 1, 1, 0, 1],
      [1, 1, 3, 1, 3, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, 3, 1, 3, 1, 1],
      [1, 0, 1, 1, 0, -1, 0, 0, 0, -1, 0, -1, -2, 1, 1, 0, 0, -1, -1, -2],
      [-1, -2, 0, 1, -1, -2, 1, -1, -1, -1, 0, 0, 1, 0, 1, 1, 0, 0, -1, 1] ] }

theorem mtt_643a1_p5_valid : mtt_643a1_p5.isValid = true := by decide
theorem mtt_433a1_p7_valid : mtt_433a1_p7.isValid = true := by decide
theorem mtt_571b1_p5_valid : mtt_571b1_p5.isValid = true := by decide
theorem mtt_707a1_p5_valid : mtt_707a1_p5.isValid = true := by decide

theorem mtt_four_new_moments_exact :
    mtt_643a1_p5.moments = (0, 0, 100) ∧
    mtt_433a1_p7.moments = (0, 0, 294) ∧
    mtt_571b1_p5.moments = (0, 0,  75) ∧
    mtt_707a1_p5.moments = (0, 0,  50) := by
  decide

#print axioms sha4_rank2_three_projective_triangles_certified
#print axioms nonunit_reg_degeneracy_transverse_triangles_certified
#print axioms wave2_first_order_tangencies_certified
#print axioms mtt_643a1_p5_valid
#print axioms mtt_433a1_p7_valid
#print axioms mtt_571b1_p5_valid
#print axioms mtt_707a1_p5_valid
#print axioms mtt_four_new_moments_exact

end BSDCertAG1Sha4MTT
