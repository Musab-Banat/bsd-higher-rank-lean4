import BSDRank2.TwoIsogenyDescent20Curves
import BSDRank2.TwoIsogenySoundness

/-!
# Wave-10 Unified Semantic Soundness for All 134 2-Isogeny Obstructions (20 Curves, Pure Lean 4.36.0)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.
Certifies semantic soundness (both Archimedean `s.m = 0` and modular `0 < s.m`, `0 < s.p`,
`s.p ∣ s.m` via `Nat.mod_mod_of_dvd`) for all 134 homogeneous spaces in
`TwoIsogenyDescent20Curves.allObstructions` (`1088j1`–`2688q1`), delegating the core
quartic and modular soundness proofs directly to `TwoIsogenySoundness` (Wave 43 DRY).
Combined with `TwoIsogenyWave8Soundness` (32 spaces), this closes all 166/166
minimal-conductor non-CM rank-2 homogeneous spaces.
-/

namespace TwoIsogeny20Soundness

open TwoIsogenyDescentWave8 (ObsSpec modNat obstructedLocal)
open TwoIsogenyDescent20Curves (allObstructions all_134_homogeneous_spaces_obstructed)

theorem obstructedLocal20_arch_sound (s : ObsSpec) (hm : s.m = 0)
    (hobs : obstructedLocal s = true) (w z t : Int) (hprim : z ≠ 0 ∨ t ≠ 0) :
    w * w ≠ s.d * (z * z) * (z * z) + s.a * (z * z) * (t * t) + s.c * (t * t) * (t * t) :=
  TwoIsogenySoundness.obstructedLocal_arch_sound s hm hobs w z t hprim

theorem obstructedLocal20_mod_sound (s : ObsSpec)
    (hm_pos : 0 < s.m) (hp_pos : 0 < s.p) (hpm : s.p ∣ s.m)
    (hobs : obstructedLocal s = true) (w z t : Nat)
    (hprim : ¬ (z % s.p = 0 ∧ t % s.p = 0)) :
    ((w % s.m) * (w % s.m)) % s.m ≠
      (modNat s.d s.m * ((((z % s.m) * (z % s.m)) % s.m) * (((z % s.m) * (z % s.m)) % s.m) % s.m) +
       modNat s.a s.m * (((z % s.m) * (z % s.m)) % s.m) * (((t % s.m) * (t % s.m)) % s.m) +
       modNat s.c s.m * ((((t % s.m) * (t % s.m)) % s.m) * (((t % s.m) * (t % s.m)) % s.m) % s.m)) % s.m :=
  TwoIsogenySoundness.obstructedLocal_mod_sound s hm_pos hp_pos hpm hobs w z t hprim

def validSpec20 (s : ObsSpec) : Bool :=
  s.m == 0 || (s.p > 0 && s.m % s.p == 0)

set_option maxRecDepth 4096 in
theorem curves20_all_134_valid_spec :
    allObstructions.all validSpec20 = true := by decide

theorem curves20_all_134_semantically_sound (s : ObsSpec) (hs : s ∈ allObstructions) :
    (s.m = 0 ∧ ∀ w z t : Int, (z ≠ 0 ∨ t ≠ 0) →
      w * w ≠ s.d * (z * z) * (z * z) + s.a * (z * z) * (t * t) + s.c * (t * t) * (t * t)) ∨
    (0 < s.m ∧ 0 < s.p ∧ s.p ∣ s.m ∧ ∀ w z t : Nat, ¬ (z % s.p = 0 ∧ t % s.p = 0) →
      ((w % s.m) * (w % s.m)) % s.m ≠
        (modNat s.d s.m * ((((z % s.m) * (z % s.m)) % s.m) * (((z % s.m) * (z % s.m)) % s.m) % s.m) +
         modNat s.a s.m * (((z % s.m) * (z % s.m)) % s.m) * (((t % s.m) * (t % s.m)) % s.m) +
         modNat s.c s.m * ((((t % s.m) * (t % s.m)) % s.m) * (((t % s.m) * (t % s.m)) % s.m) % s.m)) % s.m) := by
  have hobs : obstructedLocal s = true :=
    (List.all_eq_true.mp all_134_homogeneous_spaces_obstructed) s hs
  have hval : validSpec20 s = true :=
    (List.all_eq_true.mp curves20_all_134_valid_spec) s hs
  if hm : s.m = 0 then
    exact Or.inl ⟨hm, fun w z t hprim => obstructedLocal20_arch_sound s hm hobs w z t hprim⟩
  else
    have hm_pos : 0 < s.m := Nat.pos_of_ne_zero hm
    unfold validSpec20 at hval
    have hm_beq : (s.m == 0) = false := by
      cases h : (s.m == 0)
      · rfl
      · exact False.elim (hm (beq_iff_eq.mp h))
    simp only [hm_beq, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hval
    have hp_pos : 0 < s.p := hval.1
    have hpm : s.p ∣ s.m := Nat.dvd_of_mod_eq_zero hval.2
    exact Or.inr ⟨hm_pos, hp_pos, hpm, fun w z t hprim =>
      obstructedLocal20_mod_sound s hm_pos hp_pos hpm hobs w z t hprim⟩

#print axioms obstructedLocal20_arch_sound
#print axioms obstructedLocal20_mod_sound
#print axioms curves20_all_134_valid_spec
#print axioms curves20_all_134_semantically_sound

end TwoIsogeny20Soundness
