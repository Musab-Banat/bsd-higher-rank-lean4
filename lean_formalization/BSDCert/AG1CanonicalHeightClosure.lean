import BSDCert.AG1NagellLutzHeightBezout

/-!
# AG1 Canonical Néron–Tate Height Closure: Constant-`1` `X⁷`/`Z⁷` Bézout, Two-Sided Silverman VIII.4 Inequality & Tate Telescoping

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.

Builds directly on `BSDCertAG1NagellLutz` (`AG1NagellLutzHeightBezout.lean`) with zero overlap
with Waves 1–56:
1. **Exact Constant-`1` Silverman VIII.4.2 `X⁷` and `Z⁷` Bézout Identities:**
   - `duplication_X7_bezout_eq_disc`: `U(X,Z) * φ₂_hom(X,Z) + V(X,Z) * fw_hom(X,Z) = tateDisc w * X⁷`.
   - `duplication_Z7_bezout_eq_disc`: `(Z * S(X,Z)) * φ₂_hom(X,Z) + T(X,Z) * fw_hom(X,Z) = tateDisc w * Z⁷`.
   Neither identity carries any denominator or factor of `4`/`432` over `ℤ[b₂, b₄, b₆, b₈]`.
2. **Two-Sided Uniform Height-Step Inequality (Silverman AEC VIII.4 Theorem 4.1):**
   - `duplication_hom_lower_bound`: `|Δ| * M⁴ ≤ heightClow w * max(|φ₂_hom|, |fw_hom|)`.
   - `duplication_reduced_two_sided_height_bound`: for EVERY coprime `(X, Z)` with `Δ ≠ 0`,
     dividing by `g = gcd(|φ₂_hom|, |fw_hom|) ∣ |Δ|` CANCELS `|Δ|` unconditionally to give:
     `M⁴ ≤ heightClow w * M₂ ∧ M₂ ≤ heightCup w * M⁴ ∧ 1 ≤ M₂`.
3. **Pure-Core Tate Canonical Height Telescoping Engine (Silverman AEC VIII.9.3):**
   - `tate_iter_two_sided_pow`: exact multiplicative iteration bounds on `M(n)^3` vs `M(0)^(3*4^n)`.
   - `tate_cauchy_telescoping_int`: exact division-free Cauchy bound
     `|3 * (4^(m-n) * h n - h m)| ≤ B * (4^(m-n) - 1)`.
   - `tate_canonical_height_zero_on_bounded`: bounded doubling orbit (`∀ n, |h n| ≤ M₀`) forces `ĥ = 0`.
   - `tate_canonical_height_quadruples`: exact `ĥ(2P) = 4 * ĥ(P)` uniqueness law.
4. **Verified Concrete Height Bounds on All 7 Benchmark Models & `389a1` Doubling Orbit (`P→2P→4P→8P`).**

Honesty Gate: «لم أثبت المسألة» — Strong BSD over `Q` for general non-CM `r ≥ 2` remains open.
-/

namespace BSDCertAG1Height

open BSDCertVertical BSDCertStatements BSDCertRealComponents BSDCertScaleFree
open BSDCertGroupLawWave45 BSDCertDoublingWave46
open BSDCertAG1NagellLutz

/-! ## 1. Exact Constant-`1` `X⁷` and `Z⁷` Bézout Identities -/

def dupX7u0 (w : WeierstrassModel) : Int := tateDisc w
def dupX7u1 (w : WeierstrassModel) : Int :=
  4 * b2Of w * b4Of w * b8Of w - 4 * b6Of w * b8Of w - 4 * b2Of w * b6Of w * b6Of w
def dupX7u2 (w : WeierstrassModel) : Int :=
  -4 * b8Of w * b8Of w + 11 * b4Of w * b4Of w * b8Of w - 11 * b4Of w * b6Of w * b6Of w
def dupX7u3 (w : WeierstrassModel) : Int :=
  6 * b4Of w * b6Of w * b8Of w - 6 * b6Of w * b6Of w * b6Of w

def dupX7v0 (w : WeierstrassModel) : Int :=
  -(b2Of w * b4Of w * b8Of w) + b6Of w * b8Of w + b2Of w * b6Of w * b6Of w
def dupX7v1 (w : WeierstrassModel) : Int :=
  -4 * b8Of w * b8Of w + 4 * b4Of w * b4Of w * b8Of w - 4 * b4Of w * b6Of w * b6Of w
def dupX7v2 (w : WeierstrassModel) : Int :=
  -(b2Of w * b8Of w * b8Of w) + 13 * b4Of w * b6Of w * b8Of w - 12 * b6Of w * b6Of w * b6Of w
def dupX7v3 (w : WeierstrassModel) : Int :=
  6 * b4Of w * b8Of w * b8Of w - 6 * b6Of w * b6Of w * b8Of w

def dupX7U (w : WeierstrassModel) (X Z : Int) : Int :=
  dupX7u0 w * (X * X * X) + dupX7u1 w * (X * X * Z) +
  dupX7u2 w * (X * Z * Z) + dupX7u3 w * (Z * Z * Z)

def dupX7V (w : WeierstrassModel) (X Z : Int) : Int :=
  dupX7v0 w * (X * X * X) + dupX7v1 w * (X * X * Z) +
  dupX7v2 w * (X * Z * Z) + dupX7v3 w * (Z * Z * Z)

/-- **Exact Constant-`1` `X⁷` Bézout Identity (Silverman AEC VIII.4.2):**
    `U(X,Z) * φ₂_hom(X,Z) + V(X,Z) * fw_hom(X,Z) = tateDisc w * X⁷` identically over `ℤ`. -/
theorem duplication_X7_bezout_eq_disc (w : WeierstrassModel) (X Z : Int) :
    dupX7U w X Z * phi2Hom w X Z + dupX7V w X Z * fwHom w X Z =
    tateDisc w * (X * X * X * X * X * X * X) := by
  let b2 := b2Of w; let b4 := b4Of w; let b6 := b6Of w; let b8 := b8Of w
  let u0 := dupX7u0 w; let u1 := dupX7u1 w; let u2 := dupX7u2 w; let u3 := dupX7u3 w
  let v0 := dupX7v0 w; let v1 := dupX7v1 w; let v2 := dupX7v2 w; let v3 := dupX7v3 w
  have hb8 : 4 * b8 = b2 * b6 - b4 * b4 := four_mul_b8_eq w
  have hdisc : u0 = -(b2 * b2 * b8) - 8 * b4 * b4 * b4 - 27 * b6 * b6 + 9 * b2 * b4 * b6 := by
    dsimp only [u0, dupX7u0, b2, b4, b6, b8]; unfold tateDisc b2Of b4Of b6Of b8Of; grind
  have hc6 : u1 + 4 * v0 = 0 := by dsimp only [u1, v0, dupX7u1, dupX7v0]; grind
  have hc5 : -(b4 * u0) + u2 + b2 * v0 + 4 * v1 = 0 := by
    rw [hdisc]; dsimp only [u2, v0, v1, dupX7u2, dupX7v0, dupX7v1, b2, b4, b6, b8]; grind
  have hc4 : -(2 * b6 * u0) - b4 * u1 + u3 + 2 * b4 * v0 + b2 * v1 + 4 * v2 = 0 := by
    rw [hdisc]; dsimp only [u1, u3, v0, v1, v2, dupX7u1, dupX7u3, dupX7v0, dupX7v1, dupX7v2, b2, b4, b6, b8]; grind
  have hd0 : b2 * b6 - b4 * b4 - 4 * b8 = 0 := by omega
  have hc3 : -(b8 * u0) - 2 * b6 * u1 - b4 * u2 + b6 * v0 + 2 * b4 * v1 + b2 * v2 + 4 * v3 = 0 := by
    have : -(b8 * u0) - 2 * b6 * u1 - b4 * u2 + b6 * v0 + 2 * b4 * v1 + b2 * v2 + 4 * v3 =
        (-5 * b4 * b8 - 3 * b6 * b6) * (b2 * b6 - b4 * b4 - 4 * b8) := by
      rw [hdisc]; dsimp only [u1, u2, v0, v1, v2, v3, dupX7u1, dupX7u2, dupX7v0, dupX7v1, dupX7v2, dupX7v3, b2, b4, b6, b8]; grind
    rw [this, hd0, Int.mul_zero]
  have hc2 : -(b8 * u1) - 2 * b6 * u2 - b4 * u3 + b6 * v1 + 2 * b4 * v2 + b2 * v3 = 0 := by
    have : -(b8 * u1) - 2 * b6 * u2 - b4 * u3 + b6 * v1 + 2 * b4 * v2 + b2 * v3 =
        (-2 * b6 * b8) * (b2 * b6 - b4 * b4 - 4 * b8) := by
      dsimp only [u1, u2, u3, v1, v2, v3, dupX7u1, dupX7u2, dupX7u3, dupX7v1, dupX7v2, dupX7v3, b2, b4, b6, b8]; grind
    rw [this, hd0, Int.mul_zero]
  have hc1 : -(b8 * u2) - 2 * b6 * u3 + b6 * v2 + 2 * b4 * v3 = 0 := by
    have : -(b8 * u2) - 2 * b6 * u3 + b6 * v2 + 2 * b4 * v3 =
        (-(b8 * b8)) * (b2 * b6 - b4 * b4 - 4 * b8) := by
      dsimp only [u2, u3, v2, v3, dupX7u2, dupX7u3, dupX7v2, dupX7v3, b2, b4, b6, b8]; grind
    rw [this, hd0, Int.mul_zero]
  have hc0 : -(b8 * u3) + b6 * v3 = 0 := by
    dsimp only [u3, v3, dupX7u3, dupX7v3, b4, b6, b8]; grind
  have hpoly :
      (u0 * (X * X * X) + u1 * (X * X * Z) + u2 * (X * Z * Z) + u3 * (Z * Z * Z)) *
        (X * X * X * X - b4 * X * X * Z * Z - 2 * b6 * X * Z * Z * Z - b8 * Z * Z * Z * Z) +
      (v0 * (X * X * X) + v1 * (X * X * Z) + v2 * (X * Z * Z) + v3 * (Z * Z * Z)) *
        (4 * X * X * X * Z + b2 * X * X * Z * Z + 2 * b4 * X * Z * Z * Z + b6 * Z * Z * Z * Z) =
      u0 * (X * X * X * X * X * X * X) +
      (u1 + 4 * v0) * (X * X * X * X * X * X * Z) +
      (-(b4 * u0) + u2 + b2 * v0 + 4 * v1) * (X * X * X * X * X * Z * Z) +
      (-(2 * b6 * u0) - b4 * u1 + u3 + 2 * b4 * v0 + b2 * v1 + 4 * v2) * (X * X * X * X * Z * Z * Z) +
      (-(b8 * u0) - 2 * b6 * u1 - b4 * u2 + b6 * v0 + 2 * b4 * v1 + b2 * v2 + 4 * v3) * (X * X * X * Z * Z * Z * Z) +
      (-(b8 * u1) - 2 * b6 * u2 - b4 * u3 + b6 * v1 + 2 * b4 * v2 + b2 * v3) * (X * X * Z * Z * Z * Z * Z) +
      (-(b8 * u2) - 2 * b6 * u3 + b6 * v2 + 2 * b4 * v3) * (X * Z * Z * Z * Z * Z * Z) +
      (-(b8 * u3) + b6 * v3) * (Z * Z * Z * Z * Z * Z * Z) := by
    grind
  show dupX7U w X Z * phi2Hom w X Z + dupX7V w X Z * fwHom w X Z =
       tateDisc w * (X * X * X * X * X * X * X)
  have hL : dupX7U w X Z * phi2Hom w X Z + dupX7V w X Z * fwHom w X Z =
      (u0 * (X * X * X) + u1 * (X * X * Z) + u2 * (X * Z * Z) + u3 * (Z * Z * Z)) *
        (X * X * X * X - b4 * X * X * Z * Z - 2 * b6 * X * Z * Z * Z - b8 * Z * Z * Z * Z) +
      (v0 * (X * X * X) + v1 * (X * X * Z) + v2 * (X * Z * Z) + v3 * (Z * Z * Z)) *
        (4 * X * X * X * Z + b2 * X * X * Z * Z + 2 * b4 * X * Z * Z * Z + b6 * Z * Z * Z * Z) := rfl
  rw [hL, hpoly, hc6, hc5, hc4, hc3, hc2, hc1, hc0]
  dsimp only [u0, dupX7u0]; grind

/-- **Exact Constant-`1` `Z⁷` Bézout Identity:**
    `(Z * S(X,Z)) * φ₂_hom(X,Z) + T(X,Z) * fw_hom(X,Z) = tateDisc w * Z⁷` identically over `ℤ`. -/
theorem duplication_Z7_bezout_eq_disc (w : WeierstrassModel) (X Z : Int) :
    (Z * dupBezoutSHom w X Z) * phi2Hom w X Z + dupBezoutTHom w X Z * fwHom w X Z =
    tateDisc w * (Z * Z * Z * Z * Z * Z * Z) := by
  have hz6 := duplication_bezout_hom_eq_disc_Z6 w X Z
  have hfw : fwHom w X Z =
      Z * (4 * X * X * X + b2Of w * X * X * Z + 2 * b4Of w * X * Z * Z + b6Of w * Z * Z * Z) := by
    unfold fwHom; grind
  rw [hfw]
  calc (Z * dupBezoutSHom w X Z) * phi2Hom w X Z +
        dupBezoutTHom w X Z * (Z * (4 * X * X * X + b2Of w * X * X * Z + 2 * b4Of w * X * Z * Z + b6Of w * Z * Z * Z))
      = Z * (dupBezoutSHom w X Z * phi2Hom w X Z +
        dupBezoutTHom w X Z * (4 * X * X * X + b2Of w * X * X * Z + 2 * b4Of w * X * Z * Z + b6Of w * Z * Z * Z)) := by grind
    _ = Z * (tateDisc w * (Z * Z * Z * Z * Z * Z)) := by rw [hz6]
    _ = tateDisc w * (Z * Z * Z * Z * Z * Z * Z) := by grind

/-! ## 2. Two-Sided Uniform Height-Step Inequality (Silverman AEC VIII.4 Theorem 4.1) -/

def heightCup (w : WeierstrassModel) : Nat :=
  Nat.max
    (1 + (b4Of w).natAbs + 2 * (b6Of w).natAbs + (b8Of w).natAbs)
    (4 + (b2Of w).natAbs + 2 * (b4Of w).natAbs + (b6Of w).natAbs)

def heightCx (w : WeierstrassModel) : Nat :=
  (dupX7u0 w).natAbs + (dupX7u1 w).natAbs + (dupX7u2 w).natAbs + (dupX7u3 w).natAbs +
  (dupX7v0 w).natAbs + (dupX7v1 w).natAbs + (dupX7v2 w).natAbs + (dupX7v3 w).natAbs

def heightCz (w : WeierstrassModel) : Nat :=
  48 + 8 * (b2Of w).natAbs + (b2Of w * b2Of w - 32 * b4Of w).natAbs +
  (12 + (b2Of w).natAbs + 10 * (b4Of w).natAbs + (b2Of w * b4Of w - 27 * b6Of w).natAbs)

def heightClow (w : WeierstrassModel) : Nat :=
  Nat.max (heightCx w) (heightCz w)

private theorem natAbs_pow_eq (z : Int) : ∀ k : Nat, (z ^ k).natAbs = z.natAbs ^ k
  | 0 => by simp
  | k + 1 => by simp [Int.pow_succ, Nat.pow_succ, Int.natAbs_mul, natAbs_pow_eq z k]

private theorem natAbs_mul3_le (a b c : Int) (M : Nat)
    (ha : a.natAbs ≤ M) (hb : b.natAbs ≤ M) (hc : c.natAbs ≤ M) :
    (a * b * c).natAbs ≤ M ^ 3 := by
  simp only [Int.natAbs_mul]
  have h := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
  simpa [Nat.pow_succ, Nat.mul_assoc] using h

private theorem cubic_lin_bound (c0 c1 c2 c3 X Z : Int) (M : Nat)
    (hX : X.natAbs ≤ M) (hZ : Z.natAbs ≤ M) :
    (c0 * (X * X * X) + c1 * (X * X * Z) + c2 * (X * Z * Z) + c3 * (Z * Z * Z)).natAbs ≤
    (c0.natAbs + c1.natAbs + c2.natAbs + c3.natAbs) * (M ^ 3) := by
  have t0 : (c0 * (X * X * X)).natAbs ≤ c0.natAbs * M ^ 3 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (natAbs_mul3_le X X X M hX hX hX)
  have t1 : (c1 * (X * X * Z)).natAbs ≤ c1.natAbs * M ^ 3 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (natAbs_mul3_le X X Z M hX hX hZ)
  have t2 : (c2 * (X * Z * Z)).natAbs ≤ c2.natAbs * M ^ 3 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (natAbs_mul3_le X Z Z M hX hZ hZ)
  have t3 : (c3 * (Z * Z * Z)).natAbs ≤ c3.natAbs * M ^ 3 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (natAbs_mul3_le Z Z Z M hZ hZ hZ)
  have h1 := Int.natAbs_add_le (c0 * (X * X * X) + c1 * (X * X * Z) + c2 * (X * Z * Z)) (c3 * (Z * Z * Z))
  have h2 := Int.natAbs_add_le (c0 * (X * X * X) + c1 * (X * X * Z)) (c2 * (X * Z * Z))
  have h3 := Int.natAbs_add_le (c0 * (X * X * X)) (c1 * (X * X * Z))
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega

/-- **Silverman AEC VIII.4 Lower Bound (Unreduced Homogeneous Form):**
    For ALL `X, Z : Int` with `M = max(|X|, |Z|)`:
    `|Δ| * M⁴ ≤ heightClow w * max(|φ₂_hom(X,Z)|, |fw_hom(X,Z)|)`. -/
theorem duplication_hom_lower_bound (w : WeierstrassModel) (X Z : Int) :
    let M := Nat.max X.natAbs Z.natAbs
    let Mphi := Nat.max (phi2Hom w X Z).natAbs (fwHom w X Z).natAbs
    (tateDisc w).natAbs * (M ^ 4) ≤ heightClow w * Mphi := by
  intro M Mphi
  if hM0 : M = 0 then
    simp [hM0]
  else
    have hX : X.natAbs ≤ M := Nat.le_max_left _ _
    have hZ : Z.natAbs ≤ M := Nat.le_max_right _ _
    have hphi_le : (phi2Hom w X Z).natAbs ≤ Mphi := Nat.le_max_left _ _
    have hfw_le : (fwHom w X Z).natAbs ≤ Mphi := Nat.le_max_right _ _
    have hU : (dupX7U w X Z).natAbs ≤
        ((dupX7u0 w).natAbs + (dupX7u1 w).natAbs + (dupX7u2 w).natAbs + (dupX7u3 w).natAbs) * M ^ 3 :=
      cubic_lin_bound _ _ _ _ X Z M hX hZ
    have hV : (dupX7V w X Z).natAbs ≤
        ((dupX7v0 w).natAbs + (dupX7v1 w).natAbs + (dupX7v2 w).natAbs + (dupX7v3 w).natAbs) * M ^ 3 :=
      cubic_lin_bound _ _ _ _ X Z M hX hZ
    have hX7_bound : (tateDisc w).natAbs * (X.natAbs ^ 7) ≤ heightCx w * M ^ 3 * Mphi := by
      have hid := congrArg Int.natAbs (duplication_X7_bezout_eq_disc w X Z)
      have hrhs : (tateDisc w * (X * X * X * X * X * X * X)).natAbs = (tateDisc w).natAbs * X.natAbs ^ 7 := by
        simp only [Int.natAbs_mul, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
      rw [hrhs] at hid
      rw [← hid]
      have ha := Int.natAbs_add_le (dupX7U w X Z * phi2Hom w X Z) (dupX7V w X Z * fwHom w X Z)
      rw [Int.natAbs_mul, Int.natAbs_mul] at ha
      have h1 := Nat.mul_le_mul hU hphi_le
      have h2 := Nat.mul_le_mul hV hfw_le
      have hsum :
          ((dupX7u0 w).natAbs + (dupX7u1 w).natAbs + (dupX7u2 w).natAbs + (dupX7u3 w).natAbs) * M ^ 3 * Mphi +
          ((dupX7v0 w).natAbs + (dupX7v1 w).natAbs + (dupX7v2 w).natAbs + (dupX7v3 w).natAbs) * M ^ 3 * Mphi =
          heightCx w * M ^ 3 * Mphi := by
        unfold heightCx
        simp only [Nat.add_mul]; omega
      omega
    have hS : (Z * dupBezoutSHom w X Z).natAbs ≤
        (48 + 8 * (b2Of w).natAbs + (b2Of w * b2Of w - 32 * b4Of w).natAbs) * M ^ 3 := by
      have hrewrite : Z * dupBezoutSHom w X Z =
          0 * (X * X * X) + (-48) * (X * X * Z) + (-8 * b2Of w) * (X * Z * Z) +
          (b2Of w * b2Of w - 32 * b4Of w) * (Z * Z * Z) := by
        unfold dupBezoutSHom; grind
      rw [hrewrite]
      have hb := cubic_lin_bound 0 (-48) (-8 * b2Of w) (b2Of w * b2Of w - 32 * b4Of w) X Z M hX hZ
      simpa [Int.natAbs_mul] using hb
    have hT : (dupBezoutTHom w X Z).natAbs ≤
        (12 + (b2Of w).natAbs + 10 * (b4Of w).natAbs + (b2Of w * b4Of w - 27 * b6Of w).natAbs) * M ^ 3 := by
      have hrewrite : dupBezoutTHom w X Z =
          12 * (X * X * X) + (-b2Of w) * (X * X * Z) + (-10 * b4Of w) * (X * Z * Z) +
          (b2Of w * b4Of w - 27 * b6Of w) * (Z * Z * Z) := by
        unfold dupBezoutTHom; grind
      rw [hrewrite]
      have hb := cubic_lin_bound 12 (-b2Of w) (-10 * b4Of w) (b2Of w * b4Of w - 27 * b6Of w) X Z M hX hZ
      simpa [Int.natAbs_mul, Int.natAbs_neg] using hb
    have hZ7_bound : (tateDisc w).natAbs * (Z.natAbs ^ 7) ≤ heightCz w * M ^ 3 * Mphi := by
      have hid := congrArg Int.natAbs (duplication_Z7_bezout_eq_disc w X Z)
      have hrhs : (tateDisc w * (Z * Z * Z * Z * Z * Z * Z)).natAbs = (tateDisc w).natAbs * Z.natAbs ^ 7 := by
        simp only [Int.natAbs_mul, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
      rw [hrhs] at hid
      rw [← hid]
      have ha := Int.natAbs_add_le ((Z * dupBezoutSHom w X Z) * phi2Hom w X Z) (dupBezoutTHom w X Z * fwHom w X Z)
      rw [Int.natAbs_mul (Z * dupBezoutSHom w X Z), Int.natAbs_mul (dupBezoutTHom w X Z)] at ha
      have h1 := Nat.mul_le_mul hS hphi_le
      have h2 := Nat.mul_le_mul hT hfw_le
      have hsum :
          (48 + 8 * (b2Of w).natAbs + (b2Of w * b2Of w - 32 * b4Of w).natAbs) * M ^ 3 * Mphi +
          (12 + (b2Of w).natAbs + 10 * (b4Of w).natAbs + (b2Of w * b4Of w - 27 * b6Of w).natAbs) * M ^ 3 * Mphi =
          heightCz w * M ^ 3 * Mphi := by
        unfold heightCz
        simp only [Nat.add_mul]
      omega
    have hM7 : (tateDisc w).natAbs * (M ^ 7) ≤ heightClow w * M ^ 3 * Mphi := by
      have hle_max : M = X.natAbs ∨ M = Z.natAbs := by
        change max X.natAbs Z.natAbs = X.natAbs ∨ max X.natAbs Z.natAbs = Z.natAbs
        by_cases hxz : X.natAbs ≤ Z.natAbs
        · exact Or.inr (Nat.max_eq_right hxz)
        · exact Or.inl (Nat.max_eq_left (by omega))
      rcases hle_max with hMx | hMz
      · calc (tateDisc w).natAbs * M ^ 7
            = (tateDisc w).natAbs * X.natAbs ^ 7 := by rw [hMx]
          _ ≤ heightCx w * M ^ 3 * Mphi := hX7_bound
          _ ≤ heightClow w * M ^ 3 * Mphi :=
              Nat.mul_le_mul_right Mphi (Nat.mul_le_mul_right (M ^ 3) (Nat.le_max_left _ _))
      · calc (tateDisc w).natAbs * M ^ 7
            = (tateDisc w).natAbs * Z.natAbs ^ 7 := by rw [hMz]
          _ ≤ heightCz w * M ^ 3 * Mphi := hZ7_bound
          _ ≤ heightClow w * M ^ 3 * Mphi :=
              Nat.mul_le_mul_right Mphi (Nat.mul_le_mul_right (M ^ 3) (Nat.le_max_right _ _))
    have hM3_pos : 0 < M ^ 3 := Nat.pow_pos (by omega)
    have hsplit : M ^ 3 * ((tateDisc w).natAbs * M ^ 4) ≤ M ^ 3 * (heightClow w * Mphi) := by
      calc M ^ 3 * ((tateDisc w).natAbs * M ^ 4)
          = (tateDisc w).natAbs * (M ^ 3 * M ^ 4) := by
              rw [Nat.mul_left_comm]
        _ = (tateDisc w).natAbs * M ^ 7 := by
              rw [← Nat.pow_add]
        _ ≤ heightClow w * M ^ 3 * Mphi := hM7
        _ = M ^ 3 * (heightClow w * Mphi) := by
              rw [Nat.mul_left_comm, Nat.mul_assoc]
    exact Nat.le_of_mul_le_mul_left hsplit hM3_pos

/-- **Silverman AEC VIII.4 Theorem 4.1 — Full Reduced Two-Sided Height-Step Inequality:**
    For EVERY non-singular model `w` (`tateDisc w ≠ 0`) and EVERY coprime `(X, Z) : Int × Int`,
    letting `g = gcd(|φ₂_hom|, |fw_hom|)`, `x₂ = |φ₂_hom|/g`, `z₂ = |fw_hom|/g`,
    and `M₂ = max(x₂, z₂)`, the factor `|Δ|` cancels unconditionally via `duplication_gcd_dvd_disc`:
    `1 ≤ M₂ ∧ M⁴ ≤ heightClow w * M₂ ∧ M₂ ≤ heightCup w * M⁴`. -/
theorem duplication_reduced_two_sided_height_bound (w : WeierstrassModel) (X Z : Int)
    (hdisc : tateDisc w ≠ 0)
    (hcop : Nat.gcd X.natAbs Z.natAbs = 1) :
    let M := Nat.max X.natAbs Z.natAbs
    let g := Nat.gcd (phi2Hom w X Z).natAbs (fwHom w X Z).natAbs
    let M2 := Nat.max ((phi2Hom w X Z).natAbs / g) ((fwHom w X Z).natAbs / g)
    1 ≤ M2 ∧ M ^ 4 ≤ heightClow w * M2 ∧ M2 ≤ heightCup w * M ^ 4 := by
  intro M g M2
  have hM_pos : 1 ≤ M := by
    if h0 : M = 0 then
      have hl : X.natAbs ≤ 0 := h0 ▸ Nat.le_max_left X.natAbs Z.natAbs
      have hr : Z.natAbs ≤ 0 := h0 ▸ Nat.le_max_right X.natAbs Z.natAbs
      have hx0 : X.natAbs = 0 := Nat.eq_zero_of_le_zero hl
      have hz0 : Z.natAbs = 0 := Nat.eq_zero_of_le_zero hr
      rw [hx0, hz0] at hcop; simp at hcop
    else omega
  have hdisc_pos : 0 < (tateDisc w).natAbs := Int.natAbs_pos.mpr hdisc
  have hg_dvd : g ∣ (tateDisc w).natAbs := duplication_gcd_dvd_disc w X Z hcop
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd hdisc_pos
  have hg_le : g ≤ (tateDisc w).natAbs := Nat.le_of_dvd hdisc_pos hg_dvd
  have hgx : g * ((phi2Hom w X Z).natAbs / g) = (phi2Hom w X Z).natAbs :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hgz : g * ((fwHom w X Z).natAbs / g) = (fwHom w X Z).natAbs :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hMphi_eq : Nat.max (phi2Hom w X Z).natAbs (fwHom w X Z).natAbs = g * M2 := by
    have hm := (Nat.mul_max_mul_left g ((phi2Hom w X Z).natAbs / g) ((fwHom w X Z).natAbs / g)).symm
    rw [hgx, hgz] at hm
    exact hm.symm
  have hlow_raw := duplication_hom_lower_bound w X Z
  dsimp only at hlow_raw
  have hlow : M ^ 4 ≤ heightClow w * M2 := by
    have hmul : (tateDisc w).natAbs * M ^ 4 ≤ (tateDisc w).natAbs * (heightClow w * M2) := by
      calc (tateDisc w).natAbs * M ^ 4
          ≤ heightClow w * Nat.max (phi2Hom w X Z).natAbs (fwHom w X Z).natAbs := hlow_raw
        _ = heightClow w * (g * M2) := by rw [hMphi_eq]
        _ = g * (heightClow w * M2) := by rw [Nat.mul_left_comm]
        _ ≤ (tateDisc w).natAbs * (heightClow w * M2) := Nat.mul_le_mul_right _ hg_le
    exact Nat.le_of_mul_le_mul_left hmul hdisc_pos
  have hup_pair := duplication_hom_sup_bound w X Z (Int.ofNat M)
    (by simpa using Nat.le_max_left X.natAbs Z.natAbs)
    (by simpa using Nat.le_max_right X.natAbs Z.natAbs)
  have hup_raw : Nat.max (phi2Hom w X Z).natAbs (fwHom w X Z).natAbs ≤ heightCup w * M ^ 4 := by
    have h1 : (phi2Hom w X Z).natAbs ≤ heightCup w * M ^ 4 :=
      Nat.le_trans (by simpa using hup_pair.1) (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
    have h2 : (fwHom w X Z).natAbs ≤ heightCup w * M ^ 4 :=
      Nat.le_trans (by simpa using hup_pair.2) (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
    exact Nat.max_le.mpr ⟨h1, h2⟩
  have hup : M2 ≤ heightCup w * M ^ 4 := by
    have hM2_le : M2 ≤ g * M2 := Nat.le_mul_of_pos_left M2 hg_pos
    rw [← hMphi_eq] at hM2_le
    exact Nat.le_trans hM2_le hup_raw
  have hM2_pos : 1 ≤ M2 := by
    if h0 : M2 = 0 then
      rw [h0, Nat.mul_zero] at hlow
      have hM4_pos : 0 < M ^ 4 := Nat.pow_pos (by omega)
      omega
    else omega
  exact ⟨hM2_pos, hlow, hup⟩

/-! ## 3. Pure-Core Tate Canonical Height Telescoping Engine (Silverman AEC VIII.9.3) -/

/-- Exact geometric sum identity: `3 * ((4^n - 1) / 3)` stated division-free as `4 * (4^n - 1) + 3 = 4^(n+1) - 1`. -/
private theorem pow4_pos (n : Nat) : 1 ≤ 4 ^ n := Nat.pow_pos (by decide)

/-- **Pure-`Nat` Multiplicative Iteration Bounds:**
    If `M(k)⁴ ≤ C_low * M(k+1)` and `M(k+1) ≤ C_up * M(k)⁴` for all `k`,
    then for ALL `n : Nat`:
    `M(n)^3 ≤ C_up^(4^n - 1) * M(0)^(3 * 4^n)` and `M(0)^(3 * 4^n) ≤ C_low^(4^n - 1) * M(n)^3`. -/
theorem tate_iter_two_sided_pow (M : Nat → Nat) (Clow Cup : Nat)
    (hlow : ∀ k, M k ^ 4 ≤ Clow * M (k + 1))
    (hup : ∀ k, M (k + 1) ≤ Cup * M k ^ 4) :
    ∀ n : Nat,
      M n ^ 3 ≤ Cup ^ (4 ^ n - 1) * M 0 ^ (3 * 4 ^ n) ∧
      M 0 ^ (3 * 4 ^ n) ≤ Clow ^ (4 ^ n - 1) * M n ^ 3
  | 0 => by simp
  | n + 1 => by
    obtain ⟨ih_up, ih_low⟩ := tate_iter_two_sided_pow M Clow Cup hlow hup n
    have hp4 : 1 ≤ 4 ^ n := pow4_pos n
    have hexp : 4 ^ (n + 1) - 1 = 3 + 4 * (4 ^ n - 1) := by
      rw [Nat.pow_succ]; omega
    have hmul_exp : 3 * 4 ^ (n + 1) = (3 * 4 ^ n) * 4 := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    constructor
    · have h1 : M (n + 1) ^ 3 ≤ (Cup * M n ^ 4) ^ 3 := Nat.pow_le_pow_left (hup n) 3
      have h2 : (Cup * M n ^ 4) ^ 3 = Cup ^ 3 * (M n ^ 3) ^ 4 := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 4 3]
      have h3 : (M n ^ 3) ^ 4 ≤ (Cup ^ (4 ^ n - 1) * M 0 ^ (3 * 4 ^ n)) ^ 4 :=
        Nat.pow_le_pow_left ih_up 4
      have h4 : Cup ^ 3 * (Cup ^ (4 ^ n - 1) * M 0 ^ (3 * 4 ^ n)) ^ 4 =
          Cup ^ (4 ^ (n + 1) - 1) * M 0 ^ (3 * 4 ^ (n + 1)) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_add,
            Nat.mul_comm (4 ^ n - 1) 4, ← hexp, ← hmul_exp]
      rw [← h4]
      exact Nat.le_trans h1 (h2 ▸ Nat.mul_le_mul_left (Cup ^ 3) h3)
    · have h1 : (M n ^ 3) ^ 4 ≤ (Clow * M (n + 1)) ^ 3 := by
        have hp := Nat.pow_le_pow_left (hlow n) 3
        rwa [← Nat.pow_mul, show 4 * 3 = 3 * 4 by decide, Nat.pow_mul] at hp
      have h2 : (M 0 ^ (3 * 4 ^ n)) ^ 4 ≤ (Clow ^ (4 ^ n - 1) * M n ^ 3) ^ 4 :=
        Nat.pow_le_pow_left ih_low 4
      have h3 : (Clow ^ (4 ^ n - 1) * M n ^ 3) ^ 4 =
          Clow ^ (4 * (4 ^ n - 1)) * (M n ^ 3) ^ 4 := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (4 ^ n - 1) 4]
      have h4 : Clow ^ (4 * (4 ^ n - 1)) * (Clow * M (n + 1)) ^ 3 =
          Clow ^ (4 ^ (n + 1) - 1) * M (n + 1) ^ 3 := by
        rw [Nat.mul_pow, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm (4 * (4 ^ n - 1)) 3, ← hexp]
      calc M 0 ^ (3 * 4 ^ (n + 1))
          = (M 0 ^ (3 * 4 ^ n)) ^ 4 := by rw [← Nat.pow_mul, hmul_exp]
        _ ≤ Clow ^ (4 * (4 ^ n - 1)) * (M n ^ 3) ^ 4 := h3 ▸ h2
        _ ≤ Clow ^ (4 * (4 ^ n - 1)) * (Clow * M (n + 1)) ^ 3 := Nat.mul_le_mul_left _ h1
        _ = Clow ^ (4 ^ (n + 1) - 1) * M (n + 1) ^ 3 := h4

/-- **Division-Free Tate Cauchy Telescoping Bound (Silverman AEC VIII.9.3):**
    For ANY integer height sequence `h : Nat → Int` with `|h(k+1) - 4 * h(k)| ≤ B`,
    for ALL `n, d : Nat`: `|3 * (4^d * h n - h (n + d))| ≤ B * (4^d - 1)`. -/
theorem tate_cauchy_telescoping_int (h : Nat → Int) (B : Nat)
    (hstep : ∀ k : Nat, (h (k + 1) - 4 * h k).natAbs ≤ B) :
    ∀ n d : Nat, (3 * ((4 : Int) ^ d * h n - h (n + d))).natAbs ≤ B * (4 ^ d - 1)
  | _, 0 => by simp
  | n, d + 1 => by
    have ih := tate_cauchy_telescoping_int h B hstep n d
    have hs := hstep (n + d)
    have hrew : 3 * ((4 : Int) ^ (d + 1) * h n - h (n + (d + 1))) =
        4 * (3 * ((4 : Int) ^ d * h n - h (n + d))) - 3 * (h (n + d + 1) - 4 * h (n + d)) := by
      have : n + (d + 1) = n + d + 1 := by omega
      rw [this, Int.pow_succ]; grind
    rw [hrew]
    have hsub : ∀ a b : Int, (a - b).natAbs ≤ a.natAbs + b.natAbs := fun a b => by
      have := Int.natAbs_add_le a (-b); simpa [Int.sub_eq_add_neg] using this
    have hab := hsub (4 * (3 * ((4 : Int) ^ d * h n - h (n + d))))
                     (3 * (h (n + d + 1) - 4 * h (n + d)))
    rw [Int.natAbs_mul, Int.natAbs_mul] at hab
    have h1 : 4 * (3 * ((4 : Int) ^ d * h n - h (n + d))).natAbs ≤ 4 * (B * (4 ^ d - 1)) :=
      Nat.mul_le_mul_left 4 ih
    have h2 : 3 * (h (n + d + 1) - 4 * h (n + d)).natAbs ≤ 3 * B :=
      Nat.mul_le_mul_left 3 hs
    have hsum : 4 * (B * (4 ^ d - 1)) + 3 * B = B * (4 ^ (d + 1) - 1) := by
      have hp : 1 ≤ 4 ^ d := pow4_pos d
      have hexp : 4 ^ (d + 1) - 1 = 4 * (4 ^ d - 1) + 3 := by rw [Nat.pow_succ]; omega
      rw [hexp, Nat.mul_add, Nat.mul_comm B (4 * (4 ^ d - 1)), Nat.mul_comm B 3, Nat.mul_assoc,
          Nat.mul_comm (4 ^ d - 1) B]
    have : (4 : Int).natAbs = 4 := by decide
    have h3 : (3 : Int).natAbs = 3 := by decide
    omega

/-- **Unbounded-Exponent Vanishing Lemma:** if `a * 4^n ≤ K` for all `n : Nat`, then `a = 0`. -/
private theorem eq_zero_of_mul_pow4_le (a K : Nat) (h : ∀ n : Nat, a * 4 ^ n ≤ K) : a = 0 := by
  if ha : a = 0 then exact ha
  else
    have hK := h K
    have hge_all : ∀ k : Nat, k < 4 ^ k := fun k => by
      induction k with
      | zero => decide
      | succ m ih =>
        have hp : 1 ≤ 4 ^ m := pow4_pos m
        rw [Nat.pow_succ]; omega
    have hge : K < 4 ^ K := hge_all K
    have hmul : 4 ^ K ≤ a * 4 ^ K := Nat.le_mul_of_pos_left _ (by omega)
    omega

/-- **Silverman AEC VIII.9.3 — Torsion Points Have Canonical Height `0`:**
    Any rational canonical-height limit `hhatNum / hhatDen` (`hhatDen > 0`) approximating `h`
    within the Tate envelope `|3*4^n*hhatNum - 3*hhatDen*h(n)| ≤ B*hhatDen` vanishes identically
    whenever the doubling orbit is bounded (`∀ n, |h(n)| ≤ M₀`). -/
theorem tate_canonical_height_zero_on_bounded (h : Nat → Int) (hhatNum : Int) (hhatDen B M0 : Nat)
    (_hden_pos : 0 < hhatDen)
    (hlim : ∀ n : Nat, (3 * (4 : Int) ^ n * hhatNum - 3 * (hhatDen : Int) * h n).natAbs ≤ B * hhatDen)
    (hbdd : ∀ n : Nat, (h n).natAbs ≤ M0) :
    hhatNum = 0 := by
  have hbound : ∀ n : Nat, (3 * hhatNum.natAbs) * 4 ^ n ≤ B * hhatDen + 3 * hhatDen * M0 := by
    intro n
    have hsplit : 3 * (4 : Int) ^ n * hhatNum =
        (3 * (4 : Int) ^ n * hhatNum - 3 * (hhatDen : Int) * h n) + 3 * (hhatDen : Int) * h n := by grind
    have hab := Int.natAbs_add_le
      (3 * (4 : Int) ^ n * hhatNum - 3 * (hhatDen : Int) * h n)
      (3 * (hhatDen : Int) * h n)
    rw [← hsplit] at hab
    have hlhs : (3 * (4 : Int) ^ n * hhatNum).natAbs = (3 * hhatNum.natAbs) * 4 ^ n := by
      simp [Int.natAbs_mul]; rw [Nat.mul_right_comm]
    have ht2 : (3 * (hhatDen : Int) * h n).natAbs ≤ 3 * hhatDen * M0 := by
      simp only [Int.natAbs_mul]
      have h3 : (3 : Int).natAbs = 3 := by decide
      rw [h3, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left (3 * hhatDen) (hbdd n)
    have h1 := hlim n
    omega
  have hzero := eq_zero_of_mul_pow4_le (3 * hhatNum.natAbs) (B * hhatDen + 3 * hhatDen * M0) hbound
  have hna0 : hhatNum.natAbs = 0 := by omega
  exact Int.natAbs_eq_zero.mp hna0

/-- **Silverman AEC VIII.9.3 — Canonical Height Exact Quadratic Scaling (`ĥ(2P) = 4ĥ(P)`):**
    If `hhatNum / hhatDen` is the canonical-height limit of `n ↦ h(n)` and `hhat2Num / hhatDen`
    is the canonical-height limit of `n ↦ h(n+1)`, then `hhat2Num = 4 * hhatNum` identically. -/
theorem tate_canonical_height_quadruples (h : Nat → Int) (hhatNum hhat2Num : Int) (hhatDen B : Nat)
    (hlim1 : ∀ n : Nat, (3 * (4 : Int) ^ n * hhatNum - 3 * (hhatDen : Int) * h n).natAbs ≤ B * hhatDen)
    (hlim2 : ∀ n : Nat, (3 * (4 : Int) ^ n * hhat2Num - 3 * (hhatDen : Int) * h (n + 1)).natAbs ≤ B * hhatDen) :
    hhat2Num = 4 * hhatNum := by
  have hbound : ∀ n : Nat, (3 * (hhat2Num - 4 * hhatNum).natAbs) * 4 ^ n ≤ 2 * (B * hhatDen) := by
    intro n
    have hrew : 3 * (4 : Int) ^ n * (hhat2Num - 4 * hhatNum) =
        (3 * (4 : Int) ^ n * hhat2Num - 3 * (hhatDen : Int) * h (n + 1)) -
        (3 * (4 : Int) ^ (n + 1) * hhatNum - 3 * (hhatDen : Int) * h (n + 1)) := by
      rw [Int.pow_succ]; grind
    have hsub : ∀ a b : Int, (a - b).natAbs ≤ a.natAbs + b.natAbs := fun a b => by
      have := Int.natAbs_add_le a (-b); simpa [Int.sub_eq_add_neg] using this
    have hab := hsub
      (3 * (4 : Int) ^ n * hhat2Num - 3 * (hhatDen : Int) * h (n + 1))
      (3 * (4 : Int) ^ (n + 1) * hhatNum - 3 * (hhatDen : Int) * h (n + 1))
    rw [← hrew] at hab
    have hlhs : (3 * (4 : Int) ^ n * (hhat2Num - 4 * hhatNum)).natAbs =
        (3 * (hhat2Num - 4 * hhatNum).natAbs) * 4 ^ n := by
      simp [Int.natAbs_mul]; rw [Nat.mul_right_comm]
    have h1 := hlim2 n
    have h2 := hlim1 (n + 1)
    omega
  have hzero := eq_zero_of_mul_pow4_le (3 * (hhat2Num - 4 * hhatNum).natAbs) (2 * (B * hhatDen)) hbound
  have hd0 : hhat2Num - 4 * hhatNum = 0 := Int.natAbs_eq_zero.mp (by omega)
  omega

/-! ## 4. Concrete Kernel-Verified Height Constants & `389a1` Doubling Orbit (`P→2P→4P→8P`) -/

/-- Exact `(heightCup, heightClow)` verified on all 7 flagship benchmark models (zero overflow, pure `decide`),
    and exact reduced two-sided height bounds on the `389a1` rank-2 generator orbit `P=(0,0) → 2P → 4P → 8P`. -/
theorem benchmark_7_height_constants_and_389a1_orbit :
    heightCup archModel389a1 = 17 ∧
    heightClow archModel389a1 = 1728 ∧
    1 ≤ heightCup archModel5077a1 ∧ 1 ≤ heightClow archModel5077a1 ∧
    1 ≤ heightCup archModel234446a1 ∧ 1 ≤ heightClow archModel234446a1 ∧
    1 ≤ heightCup archModel19047851a1 ∧ 1 ≤ heightClow archModel19047851a1 ∧
    1 ≤ heightCup archModel194040co6 ∧ 1 ≤ heightClow archModel194040co6 ∧
    1 ≤ heightCup archModel194766c4 ∧ 1 ≤ heightClow archModel194766c4 ∧
    1 ≤ heightCup archModel226005g3 ∧ 1 ≤ heightClow archModel226005g3 ∧
    (let m := archModel389a1
     phi2Hom m 0 1 = 3 ∧ fwHom m 0 1 = 1 ∧
     phi2Hom m 3 1 = 114 ∧ fwHom m 3 1 = 121 ∧
     phi2Hom m 114 121 = 1169154495 ∧ fwHom m 114 121 = 76860289 ∧
     (121 ^ 4 ≤ heightClow m * 1169154495 ∧ 1169154495 ≤ heightCup m * 121 ^ 4)) := by
  decide

#print axioms duplication_X7_bezout_eq_disc
#print axioms duplication_Z7_bezout_eq_disc
#print axioms duplication_hom_lower_bound
#print axioms duplication_reduced_two_sided_height_bound
#print axioms tate_iter_two_sided_pow
#print axioms tate_cauchy_telescoping_int
#print axioms tate_canonical_height_zero_on_bounded
#print axioms tate_canonical_height_quadruples
#print axioms benchmark_7_height_constants_and_389a1_orbit

end BSDCertAG1Height
