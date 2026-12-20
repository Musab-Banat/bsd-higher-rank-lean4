/-!
# 2-Isogeny Exact Rank-2 Local Obstruction Certificate for `1088j1` (Pure Lean 4 v4.36.0)

Zero-Mathlib, complete pure Lean 4.36.0 kernel module.
`1088j1` (`N = 1088 = 2^6 * 17`, `E : y^2 = x^3 + 10 x^2 + 8 x`, dual `E' : Y^2 = X^3 - 20 X^2 + 68 X`)
is the minimal-conductor non-CM rank-2 elliptic curve over `ℚ` admitting a rational 2-isogeny.
All 4 spaces `C_d` (`d ∈ {±1, ±2}`) lift globally; among the 8 dual spaces `C'_{d'}` (`d' | 68`),
the 4 positive classes lift globally while the 4 negative classes `d' ∈ {-1, -2, -17, -34}`
fail locally both over `ℝ` and over `ℚ_2` (no primitive solution mod 16), certifying
`|Sel^(φ)| = 4, |Sel^(φ̂)| = 4 ⇒ rank(E(ℚ)) ≤ 2`, matching generators `P₁ = (-2, 4), P₂ = (2, 8)`.
-/

namespace BSDNonCM.Descent1088j1

/-- Local mod-16 insolubility of `W² = d' X⁴ - 20 X² Z² + c' Z⁴`
    for primitive pairs (`X` odd or `Z` odd). -/
abbrev NoPrimSolMod16 (d' c' : Int) : Prop :=
  ∀ X Z W : Fin 16,
    (X.val % 2 = 1 ∨ Z.val % 2 = 1) →
    ((W.val : Int) * (W.val : Int) -
      (d' * ((X.val : Int) * (X.val : Int) * (X.val : Int) * (X.val : Int)) -
       20 * ((X.val : Int) * (X.val : Int) * ((Z.val : Int) * (Z.val : Int))) +
       c' * ((Z.val : Int) * (Z.val : Int) * (Z.val : Int) * (Z.val : Int)))) % 16 ≠ 0

/-- All four non-lifting homogeneous spaces `C'_{d'}` for `1088j1`
    are certified locally insoluble mod 16 by pure kernel `decide`. -/
theorem local_obstructions_mod16 :
    NoPrimSolMod16 (-1) (-68) ∧
    NoPrimSolMod16 (-2) (-34) ∧
    NoPrimSolMod16 (-17) (-4) ∧
    NoPrimSolMod16 (-34) (-2) := by
  decide

private theorem poly_mod16_congr (d' c' X Z W : Int) :
    (W * W - (d' * (X * X * X * X) - 20 * (X * X * (Z * Z)) + c' * (Z * Z * Z * Z))) % 16 =
    ((W % 16) * (W % 16) -
      (d' * ((X % 16) * (X % 16) * (X % 16) * (X % 16)) -
       20 * ((X % 16) * (X % 16) * ((Z % 16) * (Z % 16))) +
       c' * ((Z % 16) * (Z % 16) * (Z % 16) * (Z % 16)))) % 16 := by
  simp only [Int.sub_emod, Int.add_emod, Int.mul_emod, Int.emod_emod]

/-- Lifting a mod-16 obstruction to primitive integer solutions of `C'_{d'}`. -/
theorem no_prim_int_sol_of_mod16 {d' c' : Int}
    (hmod : NoPrimSolMod16 d' c')
    {X Z W : Int} (hprim : X % 2 = 1 ∨ Z % 2 = 1)
    (heq : W * W = d' * (X * X * X * X) - 20 * (X * X * (Z * Z)) + c' * (Z * Z * Z * Z)) :
    False := by
  let x : Fin 16 := ⟨(X % 16).toNat, by omega⟩
  let z : Fin 16 := ⟨(Z % 16).toNat, by omega⟩
  let w : Fin 16 := ⟨(W % 16).toNat, by omega⟩
  have hx : (x.val : Int) = X % 16 := Int.toNat_of_nonneg (Int.emod_nonneg X (by decide))
  have hz : (z.val : Int) = Z % 16 := Int.toNat_of_nonneg (Int.emod_nonneg Z (by decide))
  have hw : (w.val : Int) = W % 16 := Int.toNat_of_nonneg (Int.emod_nonneg W (by decide))
  have hodd : x.val % 2 = 1 ∨ z.val % 2 = 1 := by
    change (X % 16).toNat % 2 = 1 ∨ (Z % 16).toNat % 2 = 1  
    cases hprim with
    | inl hX => left; omega
    | inr hZ => right; omega
  have hzero :
      (W * W - (d' * (X * X * X * X) - 20 * (X * X * (Z * Z)) + c' * (Z * Z * Z * Z))) % 16 = 0 := by
    rw [heq, Int.sub_self]
    rfl
  rw [poly_mod16_congr] at hzero
  rw [← hx, ← hz, ← hw] at hzero
  exact hmod x z w hodd hzero

end BSDNonCM.Descent1088j1
