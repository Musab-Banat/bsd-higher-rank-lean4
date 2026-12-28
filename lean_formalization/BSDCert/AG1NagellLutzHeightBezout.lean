import BSDCert.WeierstrassTangentDoublingWave46
import BSDCert.StrongBSDScaleFreeWave40

/-!
# AG1 Nagell-Lutz & Height Bezout: Exact Silverman VIII.4 Duplication Bézout (`s φ₂ + t f_w = Δ`), Sharp Nagell–Lutz, Full Smoothness & `ψ₄`

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.

Zero-overlap extension building directly on `BSDCertDoublingWave46` (`173af14`):
1. **Universal Full Affine Smoothness (`nonsingular_all_of_disc_ne_zero`)**:
   Lifts Wave 45's 2-torsion smoothness to ALL affine points `(x, y)` on `W` when `tateDisc w ≠ 0`.
2. **Projective/Jacobian Negation Preservation (`homNegY_involutive`, `homNegY_preserves_weierstrassHom`)**.
3. **Exact Constant-`1` Silverman VIII.4 Duplication Bézout Identity (`duplication_bezout_eq_disc`)**:
   With `φ₂(x) = phi2Of w x`, `f_w(x) = weierstrassCubic w x`,
   `s(x) = -48 x² - 8 b₂ x + (b₂² - 32 b₄)`, `t(x) = 12 x³ - b₂ x² - 10 b₄ x + (b₂ b₄ - 27 b₆)`:
   **`s(x) * φ₂(x) + t(x) * f_w(x) = tateDisc w`** identically over `ℤ` (NO factor of `4` or `432`!).
4. **Sharp General-Weierstrass Nagell–Lutz Corollaries (ALL primes incl. `p = 2, 3`!)**:
   - `nagell_lutz_sharp_dvd_disc`: `F(x, y) = 0 ∧ dy² ∣ φ₂(x) → dy² ∣ tateDisc w`.
   - `nagell_lutz_sharp_dvd_four_disc`: `F(x, y) = 0 ∧ dy² ∣ 4 * φ₂(x) → dy² ∣ 4 * tateDisc w`.
   - `nagell_lutz_p_ge5_pow_dvd_disc`: for every prime `p ≥ 5`, `p^e ∣ dy² → p^e ∣ tateDisc w` (from `4 * φ₂(x)`!).
5. **Homogenized `Z⁶` Néron–Tate Cancellation Bound (Silverman AEC VIII.4 Lemma 4.2)**:
   - `duplication_bezout_hom_eq_disc_Z6`: `S_hom * φ₂_hom + T_hom * fw3 = Δ * Z⁶`.
   - `duplication_gcd_dvd_disc`: `gcd(X, Z) = 1 → gcd(φ₂_hom(X, Z), fw_hom(X, Z)) ∣ (tateDisc w).natAbs`.
   - `duplication_hom_sup_bound`: uniform archimedean height upper bound `C(w) * M⁴`.
6. **Exact `ψ₄` Factor & Sharp `226005g3` Witness (`7442² ∣ 4Δ`, `61⁴ ∣ Δ`, `ψ₄(315) = 0`)**.

Honesty Gate: «لم أثبت المسألة» — Strong BSD over `Q` for general non-CM `r ≥ 2` remains open.
-/

namespace BSDCertAG1NagellLutz

open BSDCertVertical BSDCertStatements BSDCertRealComponents BSDCertScaleFree
open BSDCertGroupLawWave45 BSDCertDoublingWave46

private theorem nat_dvd_int_of_natAbs {a : Nat} {z : Int} (h : a ∣ z.natAbs) :
    (a : Int) ∣ z := by
  have hc : (a : Int) ∣ (z.natAbs : Int) := Int.natCast_dvd_natCast.mpr h
  exact Int.dvd_trans hc (by
    rcases Int.natAbs_eq z with hz | hz
    · exact ⟨1, by omega⟩
    · exact ⟨-1, by omega⟩)

/-! ## 1. Full Affine Smoothness & Projective Negation -/

/-- **Universal Full Affine Smoothness:** `tateDisc w ≠ 0` forbids singular affine points anywhere on `W`. -/
theorem nonsingular_all_of_disc_ne_zero (w : WeierstrassModel) (x y : Int)
    (hdisc : tateDisc w ≠ 0) (hOn : weierstrassF w x y = 0) :
    weierstrassDFdx w x y ≠ 0 ∨ weierstrassDFdy w x y ≠ 0 := by
  if hdy : weierstrassDFdy w x y = 0 then
    exact Or.inl (nonsingular_two_torsion_of_disc_ne_zero w x y hdisc hOn hdy)
  else
    exact Or.inr hdy

def homNegY (w : WeierstrassModel) (X Y Z : Int) : Int :=
  -Y - w.a1 * X * Z - w.a3 * Z * Z * Z

theorem homNegY_involutive (w : WeierstrassModel) (X Y Z : Int) :
    homNegY w X (homNegY w X Y Z) Z = Y := by
  unfold homNegY; grind

theorem homNegY_preserves_weierstrassHom (w : WeierstrassModel) (X Y Z : Int) :
    weierstrassHom w X (homNegY w X Y Z) Z = weierstrassHom w X Y Z := by
  unfold weierstrassHom homNegY; grind

/-! ## 2. Exact Constant-`1` Silverman VIII.4 Duplication Bézout Identity -/

def dupBezoutS (w : WeierstrassModel) (x : Int) : Int :=
  -48 * x * x - 8 * b2Of w * x + (b2Of w * b2Of w - 32 * b4Of w)

def dupBezoutT (w : WeierstrassModel) (x : Int) : Int :=
  12 * x * x * x - b2Of w * x * x - 10 * b4Of w * x + (b2Of w * b4Of w - 27 * b6Of w)

/-- **Exact Constant-`1` Silverman VIII.4 Duplication Bézout Identity:**
    `s(x) * φ₂(x) + t(x) * f_w(x) = tateDisc w` identically over `ℤ` for all `w` and `x`. -/
theorem duplication_bezout_eq_disc (w : WeierstrassModel) (x : Int) :
    dupBezoutS w x * phi2Of w x + dupBezoutT w x * weierstrassCubic w x = tateDisc w := by
  have hb8 := four_mul_b8_eq w
  have hdisc : tateDisc w =
      -(b2Of w * b2Of w * b8Of w) - 8 * b4Of w * b4Of w * b4Of w -
      27 * b6Of w * b6Of w + 9 * b2Of w * b4Of w * b6Of w := by
    unfold tateDisc b2Of b4Of b6Of b8Of; grind
  rw [hdisc]
  unfold dupBezoutS phi2Of dupBezoutT weierstrassCubic
  grind

/-! ## 3. Sharp General-Weierstrass Nagell–Lutz Corollaries (All Primes!) -/

/-- **Sharp Nagell–Lutz Theorem (`x(2P) ∈ ℤ ⇒ dy² ∣ Δ`):** valid even at `p = 2, 3`! -/
theorem nagell_lutz_sharp_dvd_disc (w : WeierstrassModel) (x y : Int)
    (hOn : weierstrassF w x y = 0)
    (hX2 : weierstrassDFdy w x y * weierstrassDFdy w x y ∣ phi2Of w x) :
    weierstrassDFdy w x y * weierstrassDFdy w x y ∣ tateDisc w := by
  have hfw := (tangent_duplication_on_curve w x y hOn).2
  obtain ⟨k, hk⟩ := hX2
  have hbez := duplication_bezout_eq_disc w x
  rw [hk, ← hfw] at hbez
  exact ⟨dupBezoutS w x * k + dupBezoutT w x, by rw [← hbez]; grind⟩

/-- **Sharp Nagell–Lutz Theorem (`4 * x(2P) ∈ ℤ ⇒ dy² ∣ 4 * Δ`):**
    Covers ALL general-Weierstrass torsion points including `226005g3` (`x(2P) = -2461/4`)! -/
theorem nagell_lutz_sharp_dvd_four_disc (w : WeierstrassModel) (x y : Int)
    (hOn : weierstrassF w x y = 0)
    (h4X2 : weierstrassDFdy w x y * weierstrassDFdy w x y ∣ 4 * phi2Of w x) :
    weierstrassDFdy w x y * weierstrassDFdy w x y ∣ 4 * tateDisc w := by
  have hfw := (tangent_duplication_on_curve w x y hOn).2
  obtain ⟨k, hk⟩ := h4X2
  have hbez := duplication_bezout_eq_disc w x
  rw [← hfw] at hbez
  refine ⟨dupBezoutS w x * k + 4 * dupBezoutT w x, ?_⟩
  have h4 := congrArg (4 * ·) hbez
  rw [Int.mul_add] at h4
  have hs : 4 * (dupBezoutS w x * phi2Of w x) = dupBezoutS w x * (4 * phi2Of w x) := by grind
  rw [hs, hk] at h4
  rw [← h4]; grind

/-- **Odd-Prime Sharp Nagell–Lutz (`p ≥ 3: p^e ∣ dy² → p^e ∣ Δ` from `4 * x(2P) ∈ ℤ`).** -/
theorem nagell_lutz_odd_pow_dvd_disc (w : WeierstrassModel) (x y : Int) (p e : Nat)
    (hp : 2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬(d ∣ p))
    (hp3 : 3 ≤ p)
    (hOn : weierstrassF w x y = 0)
    (h4X2 : weierstrassDFdy w x y * weierstrassDFdy w x y ∣ 4 * phi2Of w x)
    (hpd : (p : Int) ^ e ∣ weierstrassDFdy w x y * weierstrassDFdy w x y) :
    (p : Int) ^ e ∣ tateDisc w := by
  have hd4 := Int.dvd_trans hpd (nagell_lutz_sharp_dvd_four_disc w x y hOn h4X2)
  have hnat_dvd : p ^ e ∣ 4 * (tateDisc w).natAbs := by
    have hcast : ((p ^ e : Nat) : Int) ∣ (4 * tateDisc w) := by rw [Int.natCast_pow]; exact hd4
    have hna := Int.natAbs_dvd_natAbs.mpr hcast
    simpa [Int.natAbs_mul] using hna
  have hnot2 : ¬(p ∣ 2) := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hnot4 : ¬(p ∣ 4) := by
    rw [show (4 : Nat) = 2 * 2 by decide]; exact prime_not_dvd_mul hp hnot2 hnot2
  have hgp : Nat.gcd p 4 = 1 := by
    have hgd := Nat.gcd_dvd_left p 4
    have hlt : Nat.gcd p 4 ≠ p := fun heq => hnot4 (heq ▸ Nat.gcd_dvd_right p 4)
    have hpos : 0 < Nat.gcd p 4 := Nat.gcd_pos_of_pos_left 4 (by omega)
    have hle : Nat.gcd p 4 ≤ p := Nat.le_of_dvd (by omega) hgd
    if h1 : Nat.gcd p 4 = 1 then exact h1
    else exact absurd hgd (hp.2 _ (by omega) (by omega))
  have hna_disc : p ^ e ∣ (tateDisc w).natAbs :=
    Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_left e hgp) hnat_dvd
  have hres := nat_dvd_int_of_natAbs hna_disc
  rwa [Int.natCast_pow] at hres

/-! ## 4. Homogenized `Z⁶` Néron–Tate Cancellation Bound (Silverman AEC VIII.4) -/

def phi2Hom (w : WeierstrassModel) (X Z : Int) : Int :=
  X * X * X * X - b4Of w * X * X * Z * Z - 2 * b6Of w * X * Z * Z * Z - b8Of w * Z * Z * Z * Z

def fwHom (w : WeierstrassModel) (X Z : Int) : Int :=
  4 * X * X * X * Z + b2Of w * X * X * Z * Z + 2 * b4Of w * X * Z * Z * Z + b6Of w * Z * Z * Z * Z

def dupBezoutSHom (w : WeierstrassModel) (X Z : Int) : Int :=
  -48 * X * X - 8 * b2Of w * X * Z + (b2Of w * b2Of w - 32 * b4Of w) * Z * Z

def dupBezoutTHom (w : WeierstrassModel) (X Z : Int) : Int :=
  12 * X * X * X - b2Of w * X * X * Z - 10 * b4Of w * X * Z * Z +
  (b2Of w * b4Of w - 27 * b6Of w) * Z * Z * Z

theorem duplication_bezout_hom_eq_disc_Z6 (w : WeierstrassModel) (X Z : Int) :
    dupBezoutSHom w X Z * phi2Hom w X Z + dupBezoutTHom w X Z *
      (4 * X * X * X + b2Of w * X * X * Z + 2 * b4Of w * X * Z * Z + b6Of w * Z * Z * Z) =
    tateDisc w * (Z * Z * Z * Z * Z * Z) := by
  have hb8 := four_mul_b8_eq w
  have hdisc : tateDisc w =
      -(b2Of w * b2Of w * b8Of w) - 8 * b4Of w * b4Of w * b4Of w -
      27 * b6Of w * b6Of w + 9 * b2Of w * b4Of w * b6Of w := by
    unfold tateDisc b2Of b4Of b6Of b8Of; grind
  rw [hdisc]
  unfold dupBezoutSHom phi2Hom dupBezoutTHom
  grind

/-- **Uniform Néron–Tate Cancellation Bound (Silverman AEC VIII.4 Lemma 4.2):**
    For ALL coprime `X, Z : Int`, `gcd(φ₂_hom(X, Z), f_w_hom(X, Z)) ∣ (tateDisc w).natAbs`. -/
theorem duplication_gcd_dvd_disc (w : WeierstrassModel) (X Z : Int)
    (hcop : Nat.gcd X.natAbs Z.natAbs = 1) :
    Nat.gcd (phi2Hom w X Z).natAbs (fwHom w X Z).natAbs ∣ (tateDisc w).natAbs := by
  let d := Nat.gcd (phi2Hom w X Z).natAbs (fwHom w X Z).natAbs
  have hd_phi : (d : Int) ∣ phi2Hom w X Z := nat_dvd_int_of_natAbs (Nat.gcd_dvd_left _ _)
  have hd_fw : (d : Int) ∣ fwHom w X Z := nat_dvd_int_of_natAbs (Nat.gcd_dvd_right _ _)
  have hcop_dZ : Nat.Coprime d Z.natAbs := by
    let g := Nat.gcd d Z.natAbs
    have hg_Z : (g : Int) ∣ Z := nat_dvd_int_of_natAbs (Nat.gcd_dvd_right d Z.natAbs)
    have hg_phi : (g : Int) ∣ phi2Hom w X Z :=
      Int.dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left d Z.natAbs)) hd_phi
    have hg_X4 : (g : Int) ∣ X * X * X * X := by
      obtain ⟨kZ, hkZ⟩ := hg_Z
      obtain ⟨kp, hkp⟩ := hg_phi
      unfold phi2Hom at hkp; rw [hkZ] at hkp
      refine ⟨kp + b4Of w * X * X * (g * kZ * kZ) + 2 * b6Of w * X * (g * g * kZ * kZ * kZ) +
              b8Of w * (g * g * g * kZ * kZ * kZ * kZ), ?_⟩
      grind
    have hg_nat_X4 : g ∣ X.natAbs ^ 4 := by
      have hna := Int.natAbs_dvd_natAbs.mpr hg_X4
      simpa [Nat.pow_succ, Int.natAbs_mul, Nat.mul_assoc] using hna
    have hg_cop_X : Nat.Coprime g X.natAbs := by
      have : Nat.gcd g X.natAbs ∣ Nat.gcd X.natAbs Z.natAbs :=
        Nat.dvd_gcd (Nat.gcd_dvd_right g X.natAbs)
          (Nat.dvd_trans (Nat.gcd_dvd_left g X.natAbs) (Nat.gcd_dvd_right d Z.natAbs))
      rw [hcop] at this
      exact Nat.eq_one_of_dvd_one this
    exact Nat.eq_one_of_dvd_one
      (Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_right 4 hg_cop_X) (by simpa using hg_nat_X4))
  let fw3 := 4 * X * X * X + b2Of w * X * X * Z + 2 * b4Of w * X * Z * Z + b6Of w * Z * Z * Z
  have hfw_fac : fwHom w X Z = Z * fw3 := by unfold fwHom; dsimp only [fw3]; grind
  have hd_fw3 : (d : Int) ∣ fw3 := by
    have hna : d ∣ Z.natAbs * fw3.natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr (hfw_fac ▸ hd_fw)
      simpa [Int.natAbs_mul] using this
    exact nat_dvd_int_of_natAbs (Nat.Coprime.dvd_of_dvd_mul_left hcop_dZ hna)
  have hbez := duplication_bezout_hom_eq_disc_Z6 w X Z
  have hd_discZ6 : (d : Int) ∣ tateDisc w * (Z * Z * Z * Z * Z * Z) := by
    obtain ⟨kp, hkp⟩ := hd_phi
    obtain ⟨kf, hkf⟩ := hd_fw3
    refine ⟨dupBezoutSHom w X Z * kp + dupBezoutTHom w X Z * kf, ?_⟩
    rw [← hbez, hkp]; dsimp only [fw3] at hkf; rw [hkf]; grind
  have hd_nat : d ∣ (Z.natAbs ^ 6) * (tateDisc w).natAbs := by
    have hna := Int.natAbs_dvd_natAbs.mpr hd_discZ6
    rw [Int.natAbs_mul, Nat.mul_comm] at hna
    have hz6 : (Z * Z * Z * Z * Z * Z).natAbs = Z.natAbs ^ 6 := by
      simp [Nat.pow_succ, Int.natAbs_mul, Nat.mul_assoc]
    rwa [hz6] at hna
  exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_right 6 hcop_dZ) hd_nat

/-- **Uniform Archimedean Height Step Upper Bound (`≤ C(w) * M⁴`).** -/
theorem duplication_hom_sup_bound (w : WeierstrassModel) (X Z M : Int)
    (hX : X.natAbs ≤ M.natAbs) (hZ : Z.natAbs ≤ M.natAbs) :
    (phi2Hom w X Z).natAbs ≤
      (1 + (b4Of w).natAbs + 2 * (b6Of w).natAbs + (b8Of w).natAbs) * (M.natAbs ^ 4) ∧
    (fwHom w X Z).natAbs ≤
      (4 + (b2Of w).natAbs + 2 * (b4Of w).natAbs + (b6Of w).natAbs) * (M.natAbs ^ 4) := by
  have hm4 : ∀ a b c d : Int, a.natAbs ≤ M.natAbs → b.natAbs ≤ M.natAbs →
      c.natAbs ≤ M.natAbs → d.natAbs ≤ M.natAbs →
      (a * b * c * d).natAbs ≤ M.natAbs ^ 4 := fun a b c d ha hb hc hd => by
    simp only [Int.natAbs_mul]
    have h3 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd
    simpa [Nat.pow_succ, Nat.mul_assoc] using h3
  have hadd := Int.natAbs_add_le
  have hsub : ∀ a b : Int, (a - b).natAbs ≤ a.natAbs + b.natAbs := fun a b => by
    have := Int.natAbs_add_le a (-b); simpa [Int.sub_eq_add_neg] using this
  constructor
  · unfold phi2Hom
    have t1 : (X * X * X * X).natAbs ≤ 1 * M.natAbs ^ 4 := by simpa using hm4 X X X X hX hX hX hX
    have t2 : (b4Of w * X * X * Z * Z).natAbs ≤ (b4Of w).natAbs * M.natAbs ^ 4 := by
      rw [show b4Of w * X * X * Z * Z = b4Of w * (X * X * Z * Z) by grind, Int.natAbs_mul]
      exact Nat.mul_le_mul_left _ (hm4 X X Z Z hX hX hZ hZ)
    have t3 : (2 * b6Of w * X * Z * Z * Z).natAbs ≤ 2 * (b6Of w).natAbs * M.natAbs ^ 4 := by
      rw [show 2 * b6Of w * X * Z * Z * Z = (2 * b6Of w) * (X * Z * Z * Z) by grind,
          Int.natAbs_mul, Int.natAbs_mul]
      exact Nat.mul_le_mul_left _ (hm4 X Z Z Z hX hZ hZ hZ)
    have t4 : (b8Of w * Z * Z * Z * Z).natAbs ≤ (b8Of w).natAbs * M.natAbs ^ 4 := by
      rw [show b8Of w * Z * Z * Z * Z = b8Of w * (Z * Z * Z * Z) by grind, Int.natAbs_mul]
      exact Nat.mul_le_mul_left _ (hm4 Z Z Z Z hZ hZ hZ hZ)
    have hs1 := hsub (X * X * X * X - b4Of w * X * X * Z * Z - 2 * b6Of w * X * Z * Z * Z) (b8Of w * Z * Z * Z * Z)
    have hs2 := hsub (X * X * X * X - b4Of w * X * X * Z * Z) (2 * b6Of w * X * Z * Z * Z)
    have hs3 := hsub (X * X * X * X) (b4Of w * X * X * Z * Z)
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega
  · unfold fwHom
    have t1 : (4 * X * X * X * Z).natAbs ≤ 4 * M.natAbs ^ 4 := by
      rw [show 4 * X * X * X * Z = 4 * (X * X * X * Z) by grind, Int.natAbs_mul]
      exact Nat.mul_le_mul_left _ (hm4 X X X Z hX hX hX hZ)
    have t2 : (b2Of w * X * X * Z * Z).natAbs ≤ (b2Of w).natAbs * M.natAbs ^ 4 := by
      rw [show b2Of w * X * X * Z * Z = b2Of w * (X * X * Z * Z) by grind, Int.natAbs_mul]
      exact Nat.mul_le_mul_left _ (hm4 X X Z Z hX hX hZ hZ)
    have t3 : (2 * b4Of w * X * Z * Z * Z).natAbs ≤ 2 * (b4Of w).natAbs * M.natAbs ^ 4 := by
      rw [show 2 * b4Of w * X * Z * Z * Z = (2 * b4Of w) * (X * Z * Z * Z) by grind,
          Int.natAbs_mul, Int.natAbs_mul]
      exact Nat.mul_le_mul_left _ (hm4 X Z Z Z hX hZ hZ hZ)
    have t4 : (b6Of w * Z * Z * Z * Z).natAbs ≤ (b6Of w).natAbs * M.natAbs ^ 4 := by
      rw [show b6Of w * Z * Z * Z * Z = b6Of w * (Z * Z * Z * Z) by grind, Int.natAbs_mul]
      exact Nat.mul_le_mul_left _ (hm4 Z Z Z Z hZ hZ hZ hZ)
    have ha1 := hadd (4 * X * X * X * Z + b2Of w * X * X * Z * Z + 2 * b4Of w * X * Z * Z * Z) (b6Of w * Z * Z * Z * Z)
    have ha2 := hadd (4 * X * X * X * Z + b2Of w * X * X * Z * Z) (2 * b4Of w * X * Z * Z * Z)
    have ha3 := hadd (4 * X * X * X * Z) (b2Of w * X * X * Z * Z)
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega

/-! ## 5. Exact `ψ₄` Factor & Sharp `226005g3` Verification -/

def psi4FactorPoly (w : WeierstrassModel) (x : Int) : Int :=
  2 * x * x * x * x * x * x + b2Of w * x * x * x * x * x +
  5 * b4Of w * x * x * x * x + 10 * b6Of w * x * x * x + 10 * b8Of w * x * x +
  (b2Of w * b8Of w - b4Of w * b6Of w) * x + (b4Of w * b8Of w - b6Of w * b6Of w)

theorem g226005g3_psi4_and_sharp_nagell_lutz :
    psi4FactorPoly archModel226005g3 315 = 0 ∧
    (weierstrassDFdy archModel226005g3 315 3563 * weierstrassDFdy archModel226005g3 315 3563) ∣
      (4 * tateDisc archModel226005g3) ∧
    (61 : Int) ^ 4 ∣ tateDisc archModel226005g3 ∧
    (dupBezoutS archModel226005g3 315 * phi2Of archModel226005g3 315 +
     dupBezoutT archModel226005g3 315 * weierstrassCubic archModel226005g3 315 =
     tateDisc archModel226005g3) := by
  refine ⟨by decide, ?_, ?_, duplication_bezout_eq_disc archModel226005g3 315⟩
  · exact ⟨-51298840905, by simp [weierstrassDFdy, tateDisc, archModel226005g3]⟩
  · exact ⟨-51298840905, by simp [tateDisc, archModel226005g3]⟩

#print axioms nonsingular_all_of_disc_ne_zero
#print axioms homNegY_involutive
#print axioms homNegY_preserves_weierstrassHom
#print axioms duplication_bezout_eq_disc
#print axioms nagell_lutz_sharp_dvd_disc
#print axioms nagell_lutz_sharp_dvd_four_disc
#print axioms nagell_lutz_odd_pow_dvd_disc
#print axioms duplication_bezout_hom_eq_disc_Z6
#print axioms duplication_gcd_dvd_disc
#print axioms duplication_hom_sup_bound
#print axioms g226005g3_psi4_and_sharp_nagell_lutz

end BSDCertAG1NagellLutz
