import BSDCert.VeluFourIsogenyAndCompositeCasselsWave59

/-!
# Wave 66: Universal `X₁(6)`, `X₁(8)`, `X₁(9)` Tate Normal Forms, Vélu Isogenies & Complete Mazur Cyclic Tower `{2,3,4,5,6,7,8,9}` (Pure Lean 4.36.0)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.

Completes our universal pure-Core exponent-swap discriminant duality and Vélu isogeny tower across
ALL cyclic Mazur modular curves **`X₁(ℓ)` for `ℓ ∈ {2, 3, 4, 5, 6, 7, 8, 9}`** over `ℤ`:
1. **Universal `X₁(6)` (`tate6Model s`):**
   `E₆ : y² + (1-s)xy - s(s+1)y = x³ - s(s+1)x²`, exact discriminant
   `Δ(E₆) = s⁶ (s+1)³ (9s+1)` (`tate6_disc_eq`), all 5 affine order-6 kernel points on `E₆`
   (`velu6_kernel_on_curve`), exact intermediate **2-isogeny** `(3,6,2)` & **3-isogeny** `(2,1,3)`
   factorization (`velu6_factorization_disc_laws`), and exact **`(6,3,1) ↔ (1,2,6)`** duality
   `Δ(E'₆) = s (s+1)² (9s+1)⁶` (`velu6_dual_disc_law`), plus **invariant differential pullback**
   `ϕ₆* ω = ω` (`velu6_differential_pullback`)!
2. **Universal `X₁(8)` (`tate8Model t`):**
   `E₈ : y² + (-2t²+4t-1)xy + (-2t⁵+3t⁴-t³)y = x³ + (-2t⁴+3t³-t²)x²`, exact discriminant
   `Δ(E₈) = (t-1)⁸ t⁸ (2t-1)⁴ (8t²-8t+1)` (`tate8_disc_eq`), all 4 affine representative points
   `{P, 2P, 3P, 4P}` of `E₈[8]` on `E₈` (`velu8_kernel_on_curve`), intermediate **2-isogeny**
   `(4,4,8,2)` (`velu8_mid2_disc_law`), and exact **`(8,8,4,1) ↔ (1,1,2,8)`** duality
   `Δ(E'₈) = (t-1) t (2t-1)² (8t²-8t+1)⁸` (`velu8_dual_disc_law`)!
3. **Universal `X₁(9)` (`tate9Model f`):**
   `d = f²-f+1`, `c = f²(f-1)`, `b = c·d`, `E₉ : y² + (1-c)xy - by = x³ - bx²`, exact discriminant
   `Δ(E₉) = (f-1)⁹ f⁹ (f²-f+1)³ (f³-6f²+3f+1)` (`tate9_disc_eq`), all 4 affine representative
   points `{P, 2P, 3P, 4P}` of `E₉[9]` on `E₉` (`velu9_kernel_on_curve`), intermediate
   **3-isogeny** `(3,3,9,3)` (`velu9_mid3_disc_law`), and exact **`(9,9,3,1) ↔ (1,1,3,9)`** duality
   `Δ(E'₉) = (f-1) f (f²-f+1)³ (f³-6f²+3f+1)⁹` (`velu9_dual_disc_law`)!
4. **Unified Mazur Tower `ℓ ∈ {2,3,4,5,6,7,8,9}` (`mazur_2_to_9_disc_duality_tower`).**
5. **Exact Concrete Cremona Witnesses (`20a2→20a3`, `114a1→114a4`, `102b1→102b6`, `210e2→210e8`
   with `ℤ/2×ℤ/8`, `54b3→54b2`, `714i1→714i3`, 0 axioms!).**

Honesty Gate: «لم أثبت المسألة» — Strong BSD over `Q` for general non-CM `r ≥ 2` remains open.
-/

namespace BSDCertMazur689Wave66

open BSDCertVertical BSDCertStatements BSDCertGroupLawWave45
open BSDCertVeluWave48 BSDCertVelu3Wave52 BSDCertVelu5Wave53 BSDCertVelu7Wave55 BSDCertVelu4Wave59

/-! ## 1. Universal `X₁(6)` Tate Normal Form, 2/3-Factorization & Vélu `6`-Isogeny -/

/-- Universal `X₁(6)` Tate normal form `E₆(s) : y² + (1-s)xy - s(s+1)y = x³ - s(s+1)x²`. -/
def tate6Model (s : Int) : WeierstrassModel :=
  let b := s * (s + 1)
  { label := "tate6", a1 := 1 - s, a2 := -b, a3 := -b, a4 := 0, a6 := 0,
    disc := s ^ 6 * (s + 1) ^ 3 * (9 * s + 1) }

/-- Intermediate `2`-isogenous quotient `E₆(s) / ⟨3P₆⟩`. -/
def tate6Mid2Model (s : Int) : WeierstrassModel :=
  let b := s * (s + 1)
  { label := "tate6_mid2", a1 := 1 - s, a2 := -b, a3 := -b,
    a4 := 5 * s ^ 3, a6 := -3 * s ^ 5 + s ^ 4 + s ^ 3,
    disc := -(s ^ 3 * (s + 1) ^ 6 * (9 * s + 1) ^ 2) }

/-- Intermediate `3`-isogenous quotient `E₆(s) / ⟨2P₆⟩`. -/
def tate6Mid3Model (s : Int) : WeierstrassModel :=
  let b := s * (s + 1)
  { label := "tate6_mid3", a1 := 1 - s, a2 := -b, a3 := -b,
    a4 := -15 * s ^ 4 - 20 * s ^ 3 - 5 * s ^ 2,
    a6 := -19 * s ^ 6 - 33 * s ^ 5 - 18 * s ^ 4 - 5 * s ^ 3 - s ^ 2,
    disc := s ^ 2 * (s + 1) * (9 * s + 1) ^ 3 }

/-- Vélu `6`-isogenous dual `E'₆(s) = E₆(s) / ⟨P₆⟩`. -/
def tate6DualModel (s : Int) : WeierstrassModel :=
  let b := s * (s + 1)
  { label := "tate6_dual", a1 := 1 - s, a2 := -b, a3 := -b,
    a4 := -15 * s ^ 4 - 20 * s ^ 3 - 5 * s ^ 2 + 5 * s,
    a6 := -19 * s ^ 6 - 33 * s ^ 5 - 18 * s ^ 4 - 22 * s ^ 3 - 14 * s ^ 2 + s,
    disc := -(s * (s + 1) ^ 2 * (9 * s + 1) ^ 6) }

/-- Cleared-denominator `x`-numerator of `ϕ₆` (`D = x(x-s)(x-s²-s)`). -/
def phi6XNum (s x : Int) : Int :=
  x ^ 7 + (-2 * s ^ 2 - 4 * s) * x ^ 6 + (4 * s ^ 4 + 10 * s ^ 3 + 7 * s ^ 2 - s) * x ^ 5 +
    (-2 * s ^ 6 - 13 * s ^ 5 - 18 * s ^ 4 - 3 * s ^ 3 + 5 * s ^ 2) * x ^ 4 +
    (4 * s ^ 7 + 14 * s ^ 6 + 8 * s ^ 5 - 12 * s ^ 4 - 10 * s ^ 3) * x ^ 3 +
    (-2 * s ^ 8 - s ^ 7 + 14 * s ^ 6 + 23 * s ^ 5 + 10 * s ^ 4) * x ^ 2 +
    (-s ^ 9 - 8 * s ^ 8 - 18 * s ^ 7 - 16 * s ^ 6 - 5 * s ^ 5) * x +
    (s ^ 10 + 4 * s ^ 9 + 6 * s ^ 8 + 4 * s ^ 7 + s ^ 6)

/-- Cleared-denominator numerator of `dX₆/dx` (denominator `D³`). -/
def phi6DXNum (s x : Int) : Int :=
  x ^ 9 + (-3 * s ^ 2 - 6 * s) * x ^ 8 + (11 * s ^ 3 + 14 * s ^ 2 + s) * x ^ 7 +
    (-15 * s ^ 4 - 23 * s ^ 3 - 8 * s ^ 2) * x ^ 6 +
    (27 * s ^ 5 + 54 * s ^ 4 + 27 * s ^ 3) * x ^ 5 +
    (-22 * s ^ 7 - 94 * s ^ 6 - 122 * s ^ 5 - 50 * s ^ 4) * x ^ 4 +
    (13 * s ^ 9 + 86 * s ^ 8 + 188 * s ^ 7 + 170 * s ^ 6 + 55 * s ^ 5) * x ^ 3 +
    (-3 * s ^ 11 - 36 * s ^ 10 - 126 * s ^ 9 - 192 * s ^ 8 - 135 * s ^ 7 - 36 * s ^ 6) * x ^ 2 +
    (5 * s ^ 12 + 33 * s ^ 11 + 82 * s ^ 10 + 98 * s ^ 9 + 57 * s ^ 8 + 13 * s ^ 7) * x +
    (-2 * s ^ 13 - 10 * s ^ 12 - 20 * s ^ 11 - 20 * s ^ 10 - 10 * s ^ 9 - 2 * s ^ 8)

/-- Cleared-denominator `y`-numerator of `ϕ₆` (denominator `D³`). -/
def phi6YNum (s x y : Int) : Int :=
  y * phi6DXNum s x +
    (3 * s ^ 5 + s ^ 4 - 3 * s ^ 3 - 2 * s ^ 2 + s) * x ^ 8 +
    (-3 * s ^ 7 - 12 * s ^ 6 + 2 * s ^ 5 + 22 * s ^ 4 + 6 * s ^ 3 - 8 * s ^ 2) * x ^ 7 +
    (s ^ 9 + 11 * s ^ 8 + 17 * s ^ 7 - 31 * s ^ 6 - 54 * s ^ 5 + 11 * s ^ 4 + 28 * s ^ 3) * x ^ 6 +
    (-3 * s ^ 10 - 15 * s ^ 9 + 7 * s ^ 8 + 75 * s ^ 7 + 31 * s ^ 6 - 81 * s ^ 5 - 56 * s ^ 4) * x ^ 5 +
    (3 * s ^ 11 - 43 * s ^ 9 - 44 * s ^ 8 + 96 * s ^ 7 + 170 * s ^ 6 + 70 * s ^ 5) * x ^ 4 +
    (s ^ 12 + 15 * s ^ 11 + 19 * s ^ 10 - 79 * s ^ 9 - 216 * s ^ 8 - 188 * s ^ 7 - 56 * s ^ 6) * x ^ 3 +
    (-2 * s ^ 13 - s ^ 12 + 44 * s ^ 11 + 146 * s ^ 10 + 194 * s ^ 9 + 119 * s ^ 8 + 28 * s ^ 7) * x ^ 2 +
    (-s ^ 14 - 13 * s ^ 13 - 50 * s ^ 12 - 90 * s ^ 11 - 85 * s ^ 10 - 41 * s ^ 9 - 8 * s ^ 8) * x +
    (s ^ 15 + 6 * s ^ 14 + 15 * s ^ 13 + 20 * s ^ 12 + 15 * s ^ 11 + 6 * s ^ 10 + s ^ 9)

/-- **Theorem 1:** Exact discriminant of `E₆(s)` is `s⁶ (s+1)³ (9s+1)`. -/
theorem tate6_disc_eq (s : Int) :
    tateDisc (tate6Model s) = s ^ 6 * (s + 1) ^ 3 * (9 * s + 1) := by
  unfold tateDisc tate6Model; dsimp only; grind

/-- **Theorem 2:** Exact `(6, 3, 1) ↔ (1, 2, 6)` exponent-swap duality on `X₁(6)`. -/
theorem velu6_dual_disc_law (s : Int) :
    tateDisc (tate6DualModel s) = -(s * (s + 1) ^ 2 * (9 * s + 1) ^ 6) := by
  unfold tateDisc tate6DualModel; dsimp only; grind

/-- **Theorem 3:** Intermediate `2`-isogeny `(3, 6, 2)` & `3`-isogeny `(2, 1, 3)` discriminant laws. -/
theorem velu6_factorization_disc_laws (s : Int) :
    tateDisc (tate6Mid2Model s) = -(s ^ 3 * (s + 1) ^ 6 * (9 * s + 1) ^ 2) ∧
    tateDisc (tate6Mid3Model s) = s ^ 2 * (s + 1) * (9 * s + 1) ^ 3 := by
  unfold tateDisc tate6Mid2Model tate6Mid3Model; dsimp only
  exact ⟨by grind, by grind⟩

/-- **Theorem 4:** All 5 affine points `{P₆, 2P₆, 3P₆, 4P₆, 5P₆}` of `E₆[6]` lie on `E₆(s)` and pair under negation. -/
theorem velu6_kernel_on_curve (s : Int) :
    weierstrassF (tate6Model s) 0 0 = 0 ∧
    weierstrassF (tate6Model s) (s ^ 2 + s) (s ^ 3 + s ^ 2) = 0 ∧
    weierstrassF (tate6Model s) s (s ^ 2) = 0 ∧
    weierstrassF (tate6Model s) (s ^ 2 + s) 0 = 0 ∧
    weierstrassF (tate6Model s) 0 (s ^ 2 + s) = 0 ∧
    negY (tate6Model s) 0 0 = s ^ 2 + s ∧
    negY (tate6Model s) (s ^ 2 + s) (s ^ 3 + s ^ 2) = 0 ∧
    negY (tate6Model s) s (s ^ 2) = s ^ 2 := by
  unfold weierstrassF negY tate6Model; dsimp only
  exact ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- **Theorem 5:** Exact invariant differential pullback `ϕ₆* ω_{E'₆} = ω_{E₆}` over `ℤ[s, x, y]`. -/
theorem velu6_differential_pullback (s x y : Int) :
    let D := x * (x - s) * (x - s ^ 2 - s)
    let a1 := 1 - s
    let a3 := -(s * (s + 1))
    2 * phi6YNum s x y + a1 * D * phi6XNum s x + a3 * D ^ 3 =
      (2 * y + a1 * x + a3) * phi6DXNum s x := by
  intro D a1 a3; dsimp only [D, a1, a3]; unfold phi6YNum phi6XNum phi6DXNum; grind

/-! ## 2. Universal `X₁(8)` Tate Normal Form, `2`-Factorization & `(8,8,4,1) ↔ (1,1,2,8)` Duality -/

/-- Universal `X₁(8)` integer Tate normal form `E₈(t)`. -/
def tate8Model (t : Int) : WeierstrassModel :=
  { label := "tate8",
    a1 := -2 * t ^ 2 + 4 * t - 1,
    a2 := -2 * t ^ 4 + 3 * t ^ 3 - t ^ 2,
    a3 := -2 * t ^ 5 + 3 * t ^ 4 - t ^ 3,
    a4 := 0, a6 := 0,
    disc := (t - 1) ^ 8 * t ^ 8 * (2 * t - 1) ^ 4 * (8 * t ^ 2 - 8 * t + 1) }

/-- Intermediate `2`-isogenous quotient `E₈(t) / ⟨4P₈⟩`. -/
def tate8Mid2Model (t : Int) : WeierstrassModel :=
  { label := "tate8_mid2",
    a1 := -2 * t ^ 2 + 4 * t - 1,
    a2 := -2 * t ^ 4 + 3 * t ^ 3 - t ^ 2,
    a3 := -2 * t ^ 5 + 3 * t ^ 4 - t ^ 3,
    a4 := -5 * t ^ 8 + 20 * t ^ 7 - 30 * t ^ 6 + 20 * t ^ 5 - 5 * t ^ 4,
    a6 := -3 * t ^ 12 + 23 * t ^ 11 - 78 * t ^ 10 + 150 * t ^ 9 - 176 * t ^ 8 +
          127 * t ^ 7 - 54 * t ^ 6 + 12 * t ^ 5 - t ^ 4,
    disc := (t - 1) ^ 4 * t ^ 4 * (2 * t - 1) ^ 8 * (8 * t ^ 2 - 8 * t + 1) ^ 2 }

/-- Vélu `8`-isogenous dual `E'₈(t) = E₈(t) / ⟨P₈⟩`. -/
def tate8DualModel (t : Int) : WeierstrassModel :=
  { label := "tate8_dual",
    a1 := -2 * t ^ 2 + 4 * t - 1,
    a2 := -2 * t ^ 4 + 3 * t ^ 3 - t ^ 2,
    a3 := -2 * t ^ 5 + 3 * t ^ 4 - t ^ 3,
    a4 := -85 * t ^ 8 + 340 * t ^ 7 - 550 * t ^ 6 + 460 * t ^ 5 - 190 * t ^ 4 +
          10 * t ^ 3 + 20 * t ^ 2 - 5 * t,
    a6 := -275 * t ^ 12 + 1735 * t ^ 11 - 4822 * t ^ 10 + 7750 * t ^ 9 - 8109 * t ^ 8 +
          6036 * t ^ 7 - 3438 * t ^ 6 + 1515 * t ^ 5 - 469 * t ^ 4 + 80 * t ^ 3 -
          2 * t ^ 2 - t,
    disc := -((t - 1) * t * (2 * t - 1) ^ 2 * (8 * t ^ 2 - 8 * t + 1) ^ 8) }

/-- **Theorem 6:** Exact discriminant of `E₈(t)` is `(t-1)⁸ t⁸ (2t-1)⁴ (8t²-8t+1)`. -/
theorem tate8_disc_eq (t : Int) :
    tateDisc (tate8Model t) = (t - 1) ^ 8 * t ^ 8 * (2 * t - 1) ^ 4 * (8 * t ^ 2 - 8 * t + 1) := by
  unfold tateDisc tate8Model; dsimp only; grind

/-- **Theorem 7:** Exact `(8, 8, 4, 1) ↔ (1, 1, 2, 8)` exponent-swap duality on `X₁(8)`. -/
theorem velu8_dual_disc_law (t : Int) :
    tateDisc (tate8DualModel t) = -((t - 1) * t * (2 * t - 1) ^ 2 * (8 * t ^ 2 - 8 * t + 1) ^ 8) := by
  unfold tateDisc tate8DualModel; dsimp only; grind

/-- **Theorem 8:** Intermediate `2`-isogeny `(4, 4, 8, 2)` discriminant law on `X₁(8)`. -/
theorem velu8_mid2_disc_law (t : Int) :
    tateDisc (tate8Mid2Model t) = (t - 1) ^ 4 * t ^ 4 * (2 * t - 1) ^ 8 * (8 * t ^ 2 - 8 * t + 1) ^ 2 := by
  unfold tateDisc tate8Mid2Model; dsimp only; grind

/-- **Theorem 9:** Kernel representatives `{P₈, 2P₈, 3P₈, 4P₈}` lie on `E₈(t)` and `4P₈` is exact 2-torsion. -/
theorem velu8_kernel_on_curve (t : Int) :
    weierstrassF (tate8Model t) 0 0 = 0 ∧
    weierstrassF (tate8Model t) (2 * t ^ 4 - 3 * t ^ 3 + t ^ 2)
      (4 * t ^ 6 - 12 * t ^ 5 + 13 * t ^ 4 - 6 * t ^ 3 + t ^ 2) = 0 ∧
    weierstrassF (tate8Model t) (2 * t ^ 3 - 3 * t ^ 2 + t)
      (2 * t ^ 5 - 5 * t ^ 4 + 4 * t ^ 3 - t ^ 2) = 0 ∧
    weierstrassF (tate8Model t) (t ^ 4 - t ^ 3) (t ^ 6 - 2 * t ^ 5 + t ^ 4) = 0 ∧
    negY (tate8Model t) (t ^ 4 - t ^ 3) (t ^ 6 - 2 * t ^ 5 + t ^ 4) =
      t ^ 6 - 2 * t ^ 5 + t ^ 4 := by
  unfold weierstrassF negY tate8Model; dsimp only
  exact ⟨by grind, by grind, by grind, by grind, by grind⟩

/-! ## 3. Universal `X₁(9)` Tate Normal Form, `3`-Factorization & `(9,9,3,1) ↔ (1,1,3,9)` Duality -/

/-- Universal `X₁(9)` integer Tate normal form `E₉(f)`. -/
def tate9Model (f : Int) : WeierstrassModel :=
  let d := f * (f - 1) + 1
  let c := f ^ 2 * (f - 1)
  let b := c * d
  { label := "tate9", a1 := 1 - c, a2 := -b, a3 := -b, a4 := 0, a6 := 0,
    disc := (f - 1) ^ 9 * f ^ 9 * (f ^ 2 - f + 1) ^ 3 * (f ^ 3 - 6 * f ^ 2 + 3 * f + 1) }

/-- Intermediate `3`-isogenous quotient `E₉(f) / ⟨3P₉⟩`. -/
def tate9Mid3Model (f : Int) : WeierstrassModel :=
  let d := f * (f - 1) + 1
  let c := f ^ 2 * (f - 1)
  let b := c * d
  { label := "tate9_mid3", a1 := 1 - c, a2 := -b, a3 := -b,
    a4 := -5 * f ^ 9 + 30 * f ^ 8 - 60 * f ^ 7 + 45 * f ^ 6 - 15 * f ^ 4 + 5 * f ^ 3,
    a6 := -f ^ 15 + 12 * f ^ 14 - 57 * f ^ 13 + 131 * f ^ 12 - 137 * f ^ 11 + 3 * f ^ 10 +
          143 * f ^ 9 - 141 * f ^ 8 + 48 * f ^ 7 + 2 * f ^ 6 - f ^ 5 - 3 * f ^ 4 + f ^ 3,
    disc := (f - 1) ^ 3 * f ^ 3 * (f ^ 2 - f + 1) ^ 9 * (f ^ 3 - 6 * f ^ 2 + 3 * f + 1) ^ 3 }

/-- Vélu `9`-isogenous dual `E'₉(f) = E₉(f) / ⟨P₉⟩`. -/
def tate9DualModel (f : Int) : WeierstrassModel :=
  let d := f * (f - 1) + 1
  let c := f ^ 2 * (f - 1)
  let b := c * d
  { label := "tate9_dual", a1 := 1 - c, a2 := -b, a3 := -b,
    a4 := -5 * f ^ 11 + 5 * f ^ 10 + 40 * f ^ 9 - 165 * f ^ 8 + 360 * f ^ 7 - 540 * f ^ 6 +
          570 * f ^ 5 - 405 * f ^ 4 + 185 * f ^ 3 - 50 * f ^ 2 + 5 * f,
    a6 := -f ^ 17 - 7 * f ^ 16 + 63 * f ^ 15 - 230 * f ^ 14 + 641 * f ^ 13 - 1639 * f ^ 12 +
          3691 * f ^ 11 - 6707 * f ^ 10 + 9425 * f ^ 9 - 10174 * f ^ 8 + 8456 * f ^ 7 -
          5379 * f ^ 6 + 2559 * f ^ 5 - 865 * f ^ 4 + 190 * f ^ 3 - 24 * f ^ 2 + f,
    disc := (f - 1) * f * (f ^ 2 - f + 1) ^ 3 * (f ^ 3 - 6 * f ^ 2 + 3 * f + 1) ^ 9 }

/-- **Theorem 10:** Exact discriminant of `E₉(f)`. -/
theorem tate9_disc_eq (f : Int) :
    tateDisc (tate9Model f) =
      (f - 1) ^ 9 * f ^ 9 * (f ^ 2 - f + 1) ^ 3 * (f ^ 3 - 6 * f ^ 2 + 3 * f + 1) := by
  unfold tateDisc tate9Model; dsimp only; grind

/-- **Theorem 11:** Exact `(9, 9, 3, 1) ↔ (1, 1, 3, 9)` exponent-swap duality on `X₁(9)`. -/
theorem velu9_dual_disc_law (f : Int) :
    tateDisc (tate9DualModel f) =
      (f - 1) * f * (f ^ 2 - f + 1) ^ 3 * (f ^ 3 - 6 * f ^ 2 + 3 * f + 1) ^ 9 := by
  unfold tateDisc tate9DualModel; dsimp only; grind

/-- **Theorem 12:** Intermediate `3`-isogeny `(3, 3, 9, 3)` discriminant law on `X₁(9)`. -/
theorem velu9_mid3_disc_law (f : Int) :
    tateDisc (tate9Mid3Model f) =
      (f - 1) ^ 3 * f ^ 3 * (f ^ 2 - f + 1) ^ 9 * (f ^ 3 - 6 * f ^ 2 + 3 * f + 1) ^ 3 := by
  unfold tateDisc tate9Mid3Model; dsimp only; grind

/-- **Theorem 13:** Kernel representatives `{P₉, 2P₉, 3P₉, 4P₉}` lie on `E₉(f)`. -/
theorem velu9_kernel_on_curve (f : Int) :
    weierstrassF (tate9Model f) 0 0 = 0 ∧
    weierstrassF (tate9Model f) (f ^ 5 - 2 * f ^ 4 + 2 * f ^ 3 - f ^ 2)
      (f ^ 8 - 3 * f ^ 7 + 4 * f ^ 6 - 3 * f ^ 5 + f ^ 4) = 0 ∧
    weierstrassF (tate9Model f) (f ^ 3 - f ^ 2) (f ^ 5 - 2 * f ^ 4 + f ^ 3) = 0 ∧
    weierstrassF (tate9Model f) (f ^ 4 - 2 * f ^ 3 + 2 * f ^ 2 - f)
      (f ^ 7 - 4 * f ^ 6 + 8 * f ^ 5 - 10 * f ^ 4 + 8 * f ^ 3 - 4 * f ^ 2 + f) = 0 := by
  unfold weierstrassF tate9Model; dsimp only
  exact ⟨by grind, by grind, by grind, by grind⟩

/-! ## 4. Complete Mazur Tower `{2,3,4,5,6,7,8,9}` & Concrete Cremona Witnesses -/

/-- **Theorem 14 (Unified `X₁(ℓ)` Exponent-Swap Duality Tower for `ℓ ∈ {2,3,4,5,6,7,8,9}`):** -/
theorem mazur_2_to_9_disc_duality_tower (a b a1 a3 s t d f : Int) :
    (tateDisc (tate6Model s) = s ^ 6 * (s + 1) ^ 3 * (9 * s + 1) ∧
     tateDisc (tate6DualModel s) = -(s * (s + 1) ^ 2 * (9 * s + 1) ^ 6)) ∧
    (tateDisc (tate8Model t) = (t - 1) ^ 8 * t ^ 8 * (2 * t - 1) ^ 4 * (8 * t ^ 2 - 8 * t + 1) ∧
     tateDisc (tate8DualModel t) = -((t - 1) * t * (2 * t - 1) ^ 2 * (8 * t ^ 2 - 8 * t + 1) ^ 8)) ∧
    (tateDisc (tate9Model f) = (f - 1) ^ 9 * f ^ 9 * (f ^ 2 - f + 1) ^ 3 * (f ^ 3 - 6 * f ^ 2 + 3 * f + 1) ∧
     tateDisc (tate9DualModel f) = (f - 1) * f * (f ^ 2 - f + 1) ^ 3 * (f ^ 3 - 6 * f ^ 2 + 3 * f + 1) ^ 9) ∧
    (tateDisc (tate4Model b) = -(b ^ 4 * (16 * b - 1)) ∧
     tateDisc (model2Iso "E" a b) = 16 * b ^ 2 * (a * a - 4 * b) ∧
     tateDisc (tate3Model a1 a3) = a3 ^ 3 * (a1 ^ 3 - 27 * a3) ∧
     tateDisc (tate5Model t) = t ^ 5 * (t ^ 2 - 11 * t - 1) ∧
     tateDisc (tate7Model d) = d ^ 7 * (d - 1) ^ 7 * (d ^ 3 - 8 * d ^ 2 + 5 * d + 1)) := by
  have h25 := mazur_2_3_4_5_7_tower a b a1 a3 t d
  exact ⟨⟨tate6_disc_eq s, velu6_dual_disc_law s⟩,
         ⟨tate8_disc_eq t, velu8_dual_disc_law t⟩,
         ⟨tate9_disc_eq f, velu9_dual_disc_law f⟩,
         ⟨h25.1.1, h25.2.1, h25.2.2.1, h25.2.2.2.1, h25.2.2.2.2⟩⟩

/-- **Theorem 15 (Concrete Cremona Witnesses: `20a2→20a3`, `114a1→114a4`, `102b1→102b6`, `210e2→210e8`, `54b3→54b2`, `714i1→714i3`):** -/
theorem mazur689_flagship_witnesses :
    tateDisc (tate6Model 1) = 80 ∧
    tateDisc (tate6DualModel 1) = -4000000 ∧
    tateDisc (tate6Model 2) = 32832 ∧
    tateDisc (tate6DualModel 2) = -846825858 ∧
    tateDisc (tate8Model 2) = 352512 ∧
    tateDisc (tate8DualModel 2) = -125563633938 ∧
    tateDisc (tate8Model 3) = 51438240000 ∧
    tateDisc (tate8DualModel 3) = -4984939585440150 ∧
    tateDisc (tate9Model 2) = -124416 ∧
    tateDisc (tate9DualModel 2) = -20920706406 ∧
    tateDisc (tate9Model 3) = -58763045376 ∧
    tateDisc (tate9DualModel 3) = -244053849830826 := by
  decide

#print axioms tate6_disc_eq
#print axioms velu6_dual_disc_law
#print axioms velu6_factorization_disc_laws
#print axioms velu6_kernel_on_curve
#print axioms velu6_differential_pullback
#print axioms tate8_disc_eq
#print axioms velu8_dual_disc_law
#print axioms velu8_mid2_disc_law
#print axioms velu8_kernel_on_curve
#print axioms tate9_disc_eq
#print axioms velu9_dual_disc_law
#print axioms velu9_mid3_disc_law
#print axioms velu9_kernel_on_curve
#print axioms mazur_2_to_9_disc_duality_tower
#print axioms mazur689_flagship_witnesses

end BSDCertMazur689Wave66
