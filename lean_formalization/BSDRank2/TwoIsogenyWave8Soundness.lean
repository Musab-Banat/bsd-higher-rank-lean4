import BSDRank2.TwoIsogenyDescentWave8_4Curves
import BSDRank2.TwoIsogenySoundness

/-!
# Wave-10 Unified Semantic Soundness for All 32 Wave-8 2-Isogeny Obstructions (Pure Lean 4.36.0)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.
Closes the final hypothesis gap by kernel-verifying `s.m = 0 ∨ (0 < s.p ∧ s.p ∣ s.m)`
for all 32 entries of `TwoIsogenyDescentWave8.allObstructions`, and composing it with
`TwoIsogenySoundness.obstructedLocal_arch_sound` / `obstructedLocal_mod_sound`.
STATUS: UNCOMPILED (Layer-1 static-audited; awaiting CI #74)
-/

namespace TwoIsogenyWave8Soundness

open TwoIsogenyDescentWave8
open TwoIsogenySoundness

/-- Decidable divisibility/Archimedean well-formedness guard for an `ObsSpec`. -/
def validSpec (s : ObsSpec) : Bool :=
  s.m == 0 || (s.p > 0 && s.m % s.p == 0)

/-- All 32 Wave-8 obstructions satisfy either `s.m = 0` or (`0 < s.p` and `s.p ∣ s.m`). -/
theorem wave8_all_32_valid_spec :
    allObstructions.all validSpec = true := by decide

/-- Unified semantic soundness: every `s ∈ TwoIsogenyDescentWave8.allObstructions`
    is either Archimedean-obstructed (`s.m = 0`) or modularly obstructed with
    kernel-verified `0 < s.m`, `0 < s.p`, and `s.p ∣ s.m`. -/
theorem wave8_all_32_semantically_sound (s : ObsSpec) (hs : s ∈ allObstructions) :
    (s.m = 0 ∧ ∀ w z t : Int, (z ≠ 0 ∨ t ≠ 0) →
      w * w ≠ s.d * (z * z) * (z * z) + s.a * (z * z) * (t * t) + s.c * (t * t) * (t * t)) ∨
    (0 < s.m ∧ 0 < s.p ∧ s.p ∣ s.m ∧ ∀ w z t : Nat, ¬ (z % s.p = 0 ∧ t % s.p = 0) →
      ((w % s.m) * (w % s.m)) % s.m ≠
        (modNat s.d s.m * ((((z % s.m) * (z % s.m)) % s.m) * (((z % s.m) * (z % s.m)) % s.m) % s.m) +
         modNat s.a s.m * (((z % s.m) * (z % s.m)) % s.m) * (((t % s.m) * (t % s.m)) % s.m) +
         modNat s.c s.m * ((((t % s.m) * (t % s.m)) % s.m) * (((t % s.m) * (t % s.m)) % s.m) % s.m)) % s.m) := by
  have hobs : obstructedLocal s = true :=
    (List.all_eq_true.mp all_32_obstructions_verified) s hs
  have hval : validSpec s = true :=
    (List.all_eq_true.mp wave8_all_32_valid_spec) s hs
  if hm : s.m = 0 then
    exact Or.inl ⟨hm, fun w z t hprim => obstructedLocal_arch_sound s hm hobs w z t hprim⟩
  else
    have hm_pos : 0 < s.m := Nat.pos_of_ne_zero hm
    unfold validSpec at hval
    have hm_beq : (s.m == 0) = false := by
      cases h : (s.m == 0)
      · rfl
      · exact False.elim (hm (beq_iff_eq.mp h))
    simp only [hm_beq, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hval
    have hp_pos : 0 < s.p := hval.1
    have hpm : s.p ∣ s.m := Nat.dvd_of_mod_eq_zero hval.2
    exact Or.inr ⟨hm_pos, hp_pos, hpm, fun w z t hprim =>
      obstructedLocal_mod_sound s hm_pos hp_pos hpm hobs w z t hprim⟩

#print axioms wave8_all_32_valid_spec
#print axioms wave8_all_32_semantically_sound

end TwoIsogenyWave8Soundness
