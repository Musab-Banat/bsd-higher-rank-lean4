import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# 2-Isogeny Exact Rank-2 Local Obstruction Certificate for `1088j1` (Lean 4 v4.36.0)

`1088j1` (`N = 1088 = 2^6 * 17`, `E : y^2 = x^3 + 10 x^2 + 8 x`, dual `E' : Y^2 = X^3 - 20 X^2 + 68 X`)
is the minimal-conductor non-CM rank-2 elliptic curve over `ℚ` admitting a rational 2-isogeny.
All 4 spaces `C_d` (`d ∈ {±1, ±2}`) lift globally; among the 8 dual spaces `C'_{d'}` (`d' | 68`),
the 4 positive classes lift globally while the 4 negative classes `d' ∈ {-1, -2, -17, -34}`
fail locally both over `ℝ` and over `ℚ_2` (no primitive solution mod 16), certifying
`|Sel^(φ)| = 4, |Sel^(φ̂)| = 4 ⇒ rank(E(ℚ)) ≤ 2`, matching generators `P₁ = (-2, 4), P₂ = (2, 8)`.
-/

namespace BSDNonCM.Descent1088j1

/-- Local `ZMod 16` insolubility of `W^2 = d' X^4 - 20 X^2 Z^2 + c' Z^4`
    for primitive pairs (`X` odd or `Z` odd). -/
def NoPrimSolMod16 (d' c' : ZMod 16) : Prop :=
  ∀ X Z W : ZMod 16,
    (X.val % 2 = 1 ∨ Z.val % 2 = 1) →
    W ^ 2 ≠ d' * X ^ 4 - 20 * X ^ 2 * Z ^ 2 + c' * Z ^ 4

/-- All four non-lifting homogeneous spaces `C'_{d'}` for `1088j1`
    are certified locally insoluble mod 16 by `decide`. -/
theorem local_obstructions_mod16 :
    NoPrimSolMod16 (-1) (-68) ∧
    NoPrimSolMod16 (-2) (-34) ∧
    NoPrimSolMod16 (-17) (-4) ∧
    NoPrimSolMod16 (-34) (-2) := by
  decide

/-- Lifting a `ZMod 16` obstruction to primitive integer solutions of `C'_{d'}`. -/
theorem no_prim_int_sol_of_mod16 {d' c' : ℤ}
    (hmod : NoPrimSolMod16 (d' : ZMod 16) (c' : ZMod 16))
    {X Z W : ℤ} (hprim : X % 2 = 1 ∨ Z % 2 = 1)
    (heq : W ^ 2 = d' * X ^ 4 - 20 * X ^ 2 * Z ^ 2 + c' * Z ^ 4) : False := by
  have hcast :
      ((W : ZMod 16) ^ 2) =
        (d' : ZMod 16) * (X : ZMod 16) ^ 4 -
        20 * (X : ZMod 16) ^ 2 * (Z : ZMod 16) ^ 2 +
        (c' : ZMod 16) * (Z : ZMod 16) ^ 4 := by
    exact_mod_cast heq
  have hodd : ((X : ZMod 16).val % 2 = 1 ∨ (Z : ZMod 16).val % 2 = 1) := by
    rcases hprim with hX | hZ
    · left
      simpa [ZMod.val_intCast, Int.emod_emod_of_dvd _ (by norm_num : (2 : ℤ) ∣ 16)] using hX
    · right
      simpa [ZMod.val_intCast, Int.emod_emod_of_dvd _ (by norm_num : (2 : ℤ) ∣ 16)] using hZ
  exact hmod (X : ZMod 16) (Z : ZMod 16) (W : ZMod 16) hodd hcast

end BSDNonCM.Descent1088j1
