import BSDRank2.TwoIsogenyDescentWave8_4Curves

/-!
# Semantic Soundness of 2-Isogeny Local Obstruction Verifier (Pure Lean 4.36.0)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`.
Closes the Wave-8 & Wave-9 Red-Team gaps: proves that `obstructedLocal s = true`
semantically rules out every primitive local solution `w² = d·z⁴ + a·z²·t² + c·t⁴`:
  - Archimedean branch (`s.m = 0`): no integer `(w, z, t)` with `(z, t) ≠ (0, 0)` exists.
  - Non-Archimedean branch (`0 < s.m`, `0 < s.p`, `s.p ∣ s.m`): for ALL `w, z, t : Nat`
    with `¬(s.p ∣ z ∧ s.p ∣ t)` (lifted cleanly from `[0, s.m)` via `Nat.mod_mod_of_dvd`),
    the modular quartic congruence fails mod `s.m`.
  - Red-Team counterexample if `s.p ∣ s.m` is omitted: `m = 16, p = 3, z = t = 19`
    (`19 % 3 = 1 ≠ 0` yet `(19 % 16) % 3 = 3 % 3 = 0`).
  - STATUS: UNCOMPILED (Layer-1 static-audited; awaiting Lean 4.36.0 CI #68)
-/

namespace TwoIsogenySoundness

open TwoIsogenyDescentWave8

/-- Every integer square is non-negative (pure Lean 4.36.0 kernel proof). -/
private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have h := Int.mul_nonneg hnx hnx
    rw [Int.neg_mul_neg] at h
    exact h

/-- Every nonzero integer has a strictly positive square. -/
private theorem int_sq_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  by_cases hpos : 0 < x
  · exact Int.mul_pos hpos hpos
  · have hneg : 0 < -x := by omega
    have h := Int.mul_pos hneg hneg
    rw [Int.neg_mul_neg] at h
    exact h

/-- Helper: product of a negative integer and a positive integer is negative. -/
private theorem int_mul_neg_of_neg_of_pos {a b : Int} (ha : a < 0) (hb : 0 < b) : a * b < 0 := by
  have h1 : 0 < -a := by omega
  have h2 : 0 < (-a) * b := Int.mul_pos h1 hb
  rw [Int.neg_mul] at h2
  omega

/-- Helper: product of a non-positive integer and a non-negative integer is non-positive. -/
private theorem int_mul_nonpos_of_nonpos_of_nonneg {a b : Int} (ha : a ≤ 0) (hb : 0 ≤ b) : a * b ≤ 0 := by
  have h1 : 0 ≤ -a := by omega
  have h2 : 0 ≤ (-a) * b := Int.mul_nonneg h1 hb
  rw [Int.neg_mul] at h2
  omega

/-- Semantic soundness for the Archimedean branch (`s.m = 0`):
    if `obstructedLocal s = true`, then `w² = d·z⁴ + a·z²·t² + c·t⁴` has no
    integer solution with `(z, t) ≠ (0, 0)`. -/
theorem obstructedLocal_arch_sound (s : ObsSpec) (hm : s.m = 0)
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

/-- Semantic soundness for the non-Archimedean modular branch (`0 < s.m`, `0 < s.p`, `s.p ∣ s.m`):
    if `obstructedLocal s = true`, then for EVERY `w, z, t : Nat` with `¬(z % s.p = 0 ∧ t % s.p = 0)`,
    the reduced residue `(z % s.m, t % s.m)` remains primitive mod `s.p` (by `s.p ∣ s.m`)
    and `w² ≢ d·(z%m)⁴ + a·(z%m)²(t%m)² + c·(t%m)⁴ (mod s.m)`. -/
theorem obstructedLocal_mod_sound (s : ObsSpec)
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

#print axioms obstructedLocal_arch_sound
#print axioms obstructedLocal_mod_sound

end TwoIsogenySoundness
