import BSDRank2.TwoIsogenyDescent20Curves

/-!
# Wave-10 Unified Semantic Soundness for All 134 2-Isogeny Obstructions (20 Curves, Pure Lean 4.36.0)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.
Certifies semantic soundness (both Archimedean `s.m = 0` and modular `0 < s.m`, `0 < s.p`,
`s.p ∣ s.m` via `Nat.mod_mod_of_dvd`) for all 134 homogeneous spaces in
`TwoIsogenyDescent20Curves.allObstructions` (`1088j1`–`2688q1`).
Combined with `TwoIsogenyWave8Soundness` (32 spaces), this closes all 166/166
minimal-conductor non-CM rank-2 homogeneous spaces.
STATUS: UNCOMPILED (Layer-1 static-audited; awaiting CI #74)
-/

namespace TwoIsogeny20Soundness

open TwoIsogenyDescent20Curves

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  if hx : 0 ≤ x then
    exact Int.mul_nonneg hx hx
  else
    have hnx : 0 ≤ -x := by omega
    have h := Int.mul_nonneg hnx hnx
    rw [Int.neg_mul_neg] at h
    exact h

private theorem int_sq_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  if hpos : 0 < x then
    exact Int.mul_pos hpos hpos
  else
    have hneg : 0 < -x := by omega
    have h := Int.mul_pos hneg hneg
    rw [Int.neg_mul_neg] at h
    exact h

private theorem int_mul_neg_of_neg_of_pos {a b : Int} (ha : a < 0) (hb : 0 < b) : a * b < 0 := by
  have h1 : 0 < -a := by omega
  have h2 : 0 < (-a) * b := Int.mul_pos h1 hb
  rw [Int.neg_mul] at h2
  omega

private theorem int_mul_nonpos_of_nonpos_of_nonneg {a b : Int} (ha : a ≤ 0) (hb : 0 ≤ b) : a * b ≤ 0 := by
  have h1 : 0 ≤ -a := by omega
  have h2 : 0 ≤ (-a) * b := Int.mul_nonneg h1 hb
  rw [Int.neg_mul] at h2
  omega

theorem obstructedLocal20_arch_sound (s : ObsSpec) (hm : s.m = 0)
    (hobs : obstructedLocal s = true) (w z t : Int) (hprim : z ≠ 0 ∨ t ≠ 0) :
    w * w ≠ s.d * (z * z) * (z * z) + s.a * (z * z) * (t * t) + s.c * (t * t) * (t * t) := by
  unfold obstructedLocal at hobs
  simp [hm] at hobs
  rcases hobs with ⟨⟨hd, hc⟩, ha⟩
  have hw : 0 ≤ w * w := int_sq_nonneg w
  have hz2 : 0 ≤ z * z := int_sq_nonneg z
  have ht2 : 0 ≤ t * t := int_sq_nonneg t
  have hz4 : 0 ≤ (z * z) * (z * z) := int_sq_nonneg (z * z)
  have ht4 : 0 ≤ (t * t) * (t * t) := int_sq_nonneg (t * t)
  have hmid : s.a * (z * z) * (t * t) ≤ 0 := by
    have h1 : s.a * (z * z) ≤ 0 := int_mul_nonpos_of_nonpos_of_nonneg ha hz2
    exact int_mul_nonpos_of_nonpos_of_nonneg h1 ht2
  have hneg_rhs :
      s.d * (z * z) * (z * z) + s.a * (z * z) * (t * t) + s.c * (t * t) * (t * t) < 0 := by
    rcases hprim with hz | ht
    · have hz2p : 0 < z * z := int_sq_pos_of_ne_zero hz
      have hz4p : 0 < (z * z) * (z * z) := Int.mul_pos hz2p hz2p
      have h1 : s.d * (z * z) * (z * z) < 0 := by
        rw [Int.mul_assoc]
        exact int_mul_neg_of_neg_of_pos hd hz4p
      have h3 : s.c * (t * t) * (t * t) ≤ 0 := by
        rw [Int.mul_assoc]
        exact int_mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt hc) ht4
      omega
    · have ht2p : 0 < t * t := int_sq_pos_of_ne_zero ht
      have ht4p : 0 < (t * t) * (t * t) := Int.mul_pos ht2p ht2p
      have h1 : s.d * (z * z) * (z * z) ≤ 0 := by
        rw [Int.mul_assoc]
        exact int_mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt hd) hz4
      have h3 : s.c * (t * t) * (t * t) < 0 := by
        rw [Int.mul_assoc]
        exact int_mul_neg_of_neg_of_pos hc ht4p
      omega
  omega

theorem obstructedLocal20_mod_sound (s : ObsSpec)
    (hm_pos : 0 < s.m) (_hp_pos : 0 < s.p) (hpm : s.p ∣ s.m)
    (hobs : obstructedLocal s = true) (w z t : Nat)
    (hprim : ¬ (z % s.p = 0 ∧ t % s.p = 0)) :
    ((w % s.m) * (w % s.m)) % s.m ≠
      (modNat s.d s.m * ((((z % s.m) * (z % s.m)) % s.m) * (((z % s.m) * (z % s.m)) % s.m) % s.m) +
       modNat s.a s.m * (((z % s.m) * (z % s.m)) % s.m) * (((t % s.m) * (t % s.m)) % s.m) +
       modNat s.c s.m * ((((t % s.m) * (t % s.m)) % s.m) * (((t % s.m) * (t % s.m)) % s.m) % s.m)) % s.m := by
  have hm_ne : s.m ≠ 0 := Nat.ne_of_gt hm_pos
  unfold obstructedLocal at hobs
  simp only [beq_iff_eq, hm_ne, ↓reduceIte] at hobs
  rw [List.all_eq_true] at hobs
  have hz_lt : z % s.m < s.m := Nat.mod_lt z hm_pos
  have ht_lt : t % s.m < s.m := Nat.mod_lt t hm_pos
  have hw_lt : w % s.m < s.m := Nat.mod_lt w hm_pos
  have h1 := hobs (z % s.m) (List.mem_range.mpr hz_lt)
  rw [List.all_eq_true] at h1
  have h2 := h1 (t % s.m) (List.mem_range.mpr ht_lt)
  have hprim_red : ¬ ((z % s.m) % s.p = 0 ∧ (t % s.m) % s.p = 0) := by
    rw [Nat.mod_mod_of_dvd z hpm, Nat.mod_mod_of_dvd t hpm]
    exact hprim
  have hcond : ((z % s.m) % s.p == 0 && (t % s.m) % s.p == 0) = false := by
    cases hz0 : ((z % s.m) % s.p == 0) <;> cases ht0 : ((t % s.m) % s.p == 0)
    · rfl
    · rfl
    · rfl
    · exfalso
      exact hprim_red ⟨beq_iff_eq.mp hz0, beq_iff_eq.mp ht0⟩
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at h2
  intro heq
  have hsq_mem : ((w % s.m) * (w % s.m)) % s.m ∈ (List.range s.m).map (fun x => (x * x) % s.m) :=
    List.mem_map.mpr ⟨w % s.m, List.mem_range.mpr hw_lt, rfl⟩
  rw [heq] at hsq_mem
  have hcontains : ((List.range s.m).map (fun x => (x * x) % s.m)).contains
      ((modNat s.d s.m * ((((z % s.m) * (z % s.m)) % s.m) * (((z % s.m) * (z % s.m)) % s.m) % s.m) +
        modNat s.a s.m * (((z % s.m) * (z % s.m)) % s.m) * (((t % s.m) * (t % s.m)) % s.m) +
        modNat s.c s.m * ((((t % s.m) * (t % s.m)) % s.m) * (((t % s.m) * (t % s.m)) % s.m) % s.m)) % s.m) = true :=
    List.contains_iff_exists_mem_beq.mpr ⟨_, hsq_mem, beq_self_eq_true _⟩
  rw [h2] at hcontains
  cases hcontains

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
