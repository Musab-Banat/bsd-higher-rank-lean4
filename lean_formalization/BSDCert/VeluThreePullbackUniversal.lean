import BSDCert.RealComponentsBridgeWave38

/-!
# Universal Vélu 3-Isogeny Differential Pullback & Curve Preservation (Pure Lean 4.36.0 Core)

Simplification refactor unifying all four family-specific Vélu `3`-isogeny pullback proofs
across Waves 81–83 (`X₁(2,6)`, `X₁(6)`, `X₁(9)`, `X₁(12)`) into one universal algebraic theorem
valid for EVERY `WeierstrassModel e` and EVERY `3`-torsion point `(x3, y3) : ℤ × ℤ`.

Key algebraic identities verified symbolically and proved in pure Lean 4.36.0 Core:
1. `velu3_differential_pullback_universal`: `ϕ₃*ω = ω` holds **unconditionally** over `ℤ[a₁..a₆, x₃, y₃, x, y]`.
2. `velu3_curve_preservation_syzygy`: `dXnum² · fw(x) - rhs = ψ₃(x₃) · (-24 D⁵ + 8(6x₃² + b₂x₃ + b₄) D³ + 12 g_y² D²)`
   whenever `F(x₃, y₃) = 0`, hence vanishes identically for every `3`-torsion point (`F(x₃, y₃) = 0 ∧ ψ₃(x₃) = 0`).

Honesty Gate: «لم أثبت المسألة» — Strong BSD over `Q` for general non-CM `r ≥ 2` remains open.
-/

namespace BSDCert

open BSDCertVertical BSDCertRealComponents

/-- General Vélu `3`-isogeny target Weierstrass model for a `3`-torsion point `(x3, y3)`. -/
def velu3QuotientModel (e : WeierstrassModel) (x3 y3 : Int) : WeierstrassModel :=
  let gx := 3 * x3 ^ 2 + 2 * e.a2 * x3 + e.a4 - e.a1 * y3
  let gy := -(2 * y3 + e.a1 * x3 + e.a3)
  let vx := 2 * gx - e.a1 * gy
  let u := gy ^ 2
  let w := u + x3 * vx
  let b2 := e.a1 * e.a1 + 4 * e.a2
  { label := "velu3_universal"
    a1 := e.a1
    a2 := e.a2
    a3 := e.a3
    a4 := e.a4 - 5 * vx
    a6 := e.a6 - b2 * vx - 7 * w
    disc := e.disc }

/-- `3`-division polynomial `ψ₃(x)` for a general Weierstrass model `e`. -/
def psi3Of (e : WeierstrassModel) (x : Int) : Int :=
  let b2 := b2Of e
  let b4 := b4Of e
  let b6 := b6Of e
  let b8 := e.a1 * e.a1 * e.a6 + 4 * e.a2 * e.a6 - e.a1 * e.a3 * e.a4 +
            e.a2 * e.a3 * e.a3 - e.a4 * e.a4
  3 * x ^ 4 + b2 * x ^ 3 + 3 * b4 * x ^ 2 + 3 * b6 * x + b8

/-- **Theorem 1 (Unconditional Universal Vélu `3`-Isogeny Differential Pullback `ϕ₃*ω = ω`):**
    Holds identically over `ℤ[a₁..a₆, x₃, y₃, x, y]` with ZERO torsion hypotheses! -/
theorem velu3_differential_pullback_universal (e : WeierstrassModel) (x3 y3 x y : Int) :
    let gx := 3 * x3 ^ 2 + 2 * e.a2 * x3 + e.a4 - e.a1 * y3
    let gy := -(2 * y3 + e.a1 * x3 + e.a3)
    let vx := 2 * gx - e.a1 * gy
    let u := gy ^ 2
    let e' := velu3QuotientModel e x3 y3
    let D := x - x3
    let Xnum := x * D ^ 2 + vx * D + u
    let dXnum := D ^ 3 - vx * D - 2 * u
    let Ynum := y * D ^ 3 - u * (2 * y + e.a1 * x + e.a3) -
                D * (vx * (e.a1 * D + y - y3) + e.a1 * u - gx * gy)
    2 * Ynum + e'.a1 * Xnum * D + e'.a3 * D ^ 3 = dXnum * (2 * y + e.a1 * x + e.a3) := by
  intro gx gy vx u e' D Xnum dXnum Ynum
  dsimp only [gx, gy, vx, u, e', D, Xnum, dXnum, Ynum, velu3QuotientModel]
  grind

private theorem velu3_syzygy_poly (x3 b2 vx u D : Int) :
    let b4 := vx - 6 * x3 ^ 2 - b2 * x3
    let b6 := u - 4 * x3 ^ 3 - b2 * x3 ^ 2 - 2 * b4 * x3
    let Xnum := x3 * D ^ 2 + D ^ 3 + vx * D + u
    let dXnum := D ^ 3 - vx * D - 2 * u
    dXnum ^ 2 * (u + 2 * vx * D + (12 * x3 + b2) * D ^ 2 + 4 * D ^ 3) -
      (4 * Xnum ^ 3 +
       b2 * Xnum ^ 2 * D ^ 2 +
       2 * (b4 - 10 * vx) * Xnum * D ^ 4 +
       (b6 - 4 * b2 * vx - 28 * (u + x3 * vx)) * D ^ 6) =
      (u * (12 * x3 + b2) - vx ^ 2) * (-6 * D ^ 5 + 2 * vx * D ^ 3 + 3 * u * D ^ 2) := by
  intro b4 b6 Xnum dXnum
  dsimp only [b4, b6, Xnum, dXnum]
  grind

/-- **Theorem 2 (Universal Vélu `3`-Isogeny Curve Preservation & Pullback):**
    For EVERY `WeierstrassModel e` and EVERY `3`-torsion point `(x3, y3)`
    (`F(x3, y3) = 0` and `ψ₃(x3) = 0`), `ϕ₃` maps `e` identically onto `velu3QuotientModel e x3 y3`
    and satisfies `ϕ₃*ω = ω`. Unifies Waves 81–83 (`X₁(2,6)`, `X₁(6)`, `X₁(9)`, `X₁(12)`). -/
theorem velu3_preserves_curve_and_pullback (e : WeierstrassModel) (x3 y3 x y : Int)
    (hOnCurve : y3 ^ 2 + e.a1 * x3 * y3 + e.a3 * y3 -
                (x3 ^ 3 + e.a2 * x3 ^ 2 + e.a4 * x3 + e.a6) = 0)
    (hPsi3 : psi3Of e x3 = 0) :
    let gx := 3 * x3 ^ 2 + 2 * e.a2 * x3 + e.a4 - e.a1 * y3
    let gy := -(2 * y3 + e.a1 * x3 + e.a3)
    let vx := 2 * gx - e.a1 * gy
    let u := gy ^ 2
    let e' := velu3QuotientModel e x3 y3
    let D := x - x3
    let Xnum := x * D ^ 2 + vx * D + u
    let dXnum := D ^ 3 - vx * D - 2 * u
    let Ynum := y * D ^ 3 - u * (2 * y + e.a1 * x + e.a3) -
                D * (vx * (e.a1 * D + y - y3) + e.a1 * u - gx * gy)
    2 * Ynum + e'.a1 * Xnum * D + e'.a3 * D ^ 3 = dXnum * (2 * y + e.a1 * x + e.a3) ∧
    dXnum ^ 2 * weierstrassCubic e x =
      4 * Xnum ^ 3 + b2Of e' * Xnum ^ 2 * D ^ 2 + 2 * b4Of e' * Xnum * D ^ 4 + b6Of e' * D ^ 6 := by
  refine ⟨velu3_differential_pullback_universal e x3 y3 x y, ?_⟩
  let D := x - x3
  have hx : x = x3 + D := by omega
  let b2 := b2Of e
  let b4 := b4Of e
  let b6 := b6Of e
  let gx := 3 * x3 ^ 2 + 2 * e.a2 * x3 + e.a4 - e.a1 * y3
  let gy := -(2 * y3 + e.a1 * x3 + e.a3)
  let vx := 2 * gx - e.a1 * gy
  let u := gy ^ 2
  have hu : u = weierstrassCubic e x3 := by
    dsimp only [u, gy, weierstrassCubic, b2Of, b4Of, b6Of]
    grind
  have hvx : vx = 6 * x3 ^ 2 + b2 * x3 + b4 := by
    dsimp only [vx, gx, gy, b2, b4, b2Of, b4Of]
    grind
  have hb4_eq : b4 = vx - 6 * x3 ^ 2 - b2 * x3 := by omega
  have hb6_eq : b6 = u - 4 * x3 ^ 3 - b2 * x3 ^ 2 - 2 * b4 * x3 := by
    have hwu : u = 4 * x3 * x3 * x3 + b2 * x3 * x3 + 2 * b4 * x3 + b6 := hu
    grind
  have hfwShift : weierstrassCubic e (x3 + D) =
      u + 2 * vx * D + (12 * x3 + b2) * D ^ 2 + 4 * D ^ 3 := by
    rw [hu, hvx]
    dsimp only [weierstrassCubic, b2, b4, b2Of, b4Of, b6Of]
    grind
  have hPsiFactor : u * (12 * x3 + b2) - vx ^ 2 = 4 * psi3Of e x3 := by
    rw [hu, hvx]
    dsimp only [weierstrassCubic, psi3Of, b2, b4, b2Of, b4Of, b6Of]
    grind
  have hb2' : b2Of (velu3QuotientModel e x3 y3) = b2 := rfl
  have hb4' : b4Of (velu3QuotientModel e x3 y3) = b4 - 10 * vx := by
    dsimp only [velu3QuotientModel, b4, b4Of, vx, gx, gy]; grind
  have hb6' : b6Of (velu3QuotientModel e x3 y3) = b6 - 4 * b2 * vx - 28 * (u + x3 * vx) := by
    dsimp only [velu3QuotientModel, b2, b6, b2Of, b6Of, vx, u, gx, gy]; grind
  have hXnum_eq : x * D ^ 2 + vx * D + u = x3 * D ^ 2 + D ^ 3 + vx * D + u := by
    rw [hx]; grind
  have hSyz := velu3_syzygy_poly x3 b2 vx u D
  dsimp only at hSyz
  rw [← hb4_eq, ← hb6_eq, hPsiFactor, hPsi3] at hSyz
  have hSyz0 : (D ^ 3 - vx * D - 2 * u) ^ 2 *
        (u + 2 * vx * D + (12 * x3 + b2) * D ^ 2 + 4 * D ^ 3) =
      4 * (x3 * D ^ 2 + D ^ 3 + vx * D + u) ^ 3 +
      b2 * (x3 * D ^ 2 + D ^ 3 + vx * D + u) ^ 2 * D ^ 2 +
      2 * (b4 - 10 * vx) * (x3 * D ^ 2 + D ^ 3 + vx * D + u) * D ^ 4 +
      (b6 - 4 * b2 * vx - 28 * (u + x3 * vx)) * D ^ 6 := by
    simp only [Int.mul_zero, Int.zero_mul] at hSyz
    omega
  change (D ^ 3 - vx * D - 2 * u) ^ 2 * weierstrassCubic e x =
    4 * (x * D ^ 2 + vx * D + u) ^ 3 +
    b2Of (velu3QuotientModel e x3 y3) * (x * D ^ 2 + vx * D + u) ^ 2 * D ^ 2 +
    2 * b4Of (velu3QuotientModel e x3 y3) * (x * D ^ 2 + vx * D + u) * D ^ 4 +
    b6Of (velu3QuotientModel e x3 y3) * D ^ 6
  rw [hb2', hb4', hb6', hXnum_eq, hx, hfwShift]
  exact hSyz0

end BSDCert

#print axioms BSDCert.velu3_differential_pullback_universal
#print axioms BSDCert.velu3_preserves_curve_and_pullback
