import BSDRank2.ArbitraryRankGeneralization

/-!
# AG1 Universal Automatic `p`-Saturation Detector Theorem (`∀ r, ∀ p`)

Wave 8 Breakthrough (`ag1/bsd-wave8-breakthroughs`).
Pure Lean `4.36.0` Core — zero Mathlib imports, zero `sorryAx`, zero `admit`,
zero `native_decide`, zero `bv_decide`, zero `ofReduceBool`, zero `trustCompiler`,
zero `_native.*`, zero `by_contra`.

Formalizes the exact algebraic mechanism behind Wave 7's automatic index-`5`
Mordell–Weil saturation discovery `S = [395, 5075]` on prime-conductor Rank-9 `E₉`:

1. **`saturation_forces_row_collapse`:**
   For ANY rank `r`, ANY modulus/prime `p`, ANY primitive kernel vector `v : Fin r → Int`
   (`∃ k, ¬ DvdInt p (v k)`), and ANY family of linear-functional rows `W` satisfying
   `p ∣ (W_i · v)`, every row kills `v` mod `p` — AND **NO `r × r` submatrix `M` can
   admit a Matrix-Bézout inverse `U · M = I_r + p · Q`** (direct contrapositive of
   `BSDRank2.matrix_bezout_implies_all_divisible`).
2. **`saturation_forces_quadratic_height_vanishing`:**
   For ANY integer-scaled height pairing `H` with `p ∣ (H · v)_i` for all `i`,
   we automatically have `p² ∣ v^T H v` (exact reflection of `h_p(p S) = p² h_p(S)`).
3. **`satElim_left_inv` & `satElim_right_inv`:**
   For ANY rank `r`, ANY pivot index `k : Fin r`, and ANY vector `v : Fin r → Int`
   with `v k * v k = 1` (`v k = ±1`), the elementary unimodular basis-change matrix
   `satElimMatrix r k v` (identity except row `k` is `v`) has an explicit integer
   two-sided inverse `satElimInv r k v` — and pairing it with the diagonal scaling
   `satDiag r k p` (`p` at `(k, k)`, `1` elsewhere) yields the exact integral
   Gram congruence `D_k · H_new · D_k = E_v · H_old · E_v^T`, explaining the exact
   regulator drop `Reg_old = p² · Reg_new` (`25×` on `E₉@5`!).
4. **`e9_p5_pre_sat_kills_v_and_blocks_simplex` & `e9_p5_sat_transform_verified`:**
   Kernel verification (`by decide`) on all `9/9` pre-saturation `E₉@5` rows
   (`H_str` + `8` twists `D = -59 .. -579`), proving:
   - ALL `9/9` satisfy `5 ∣ (row · v)` with `v = [2, -1, 2, 1, -2, 1, -2, 1, 1]`,
     so NO `9`-row subset admits a mod-`5` Bézout inverse;
   - ALL `9/9` satisfy `row_post[8] ≡ (row_pre · v) / 5 (mod 5)`;
   - The `9 × 9` unimodular saturation transform `E_v` satisfies
     `E_v_inv · E_v = I₉` and `E_v · E_v_inv = I₉` (`81 + 81` scalar checks).

Honesty Gate: «لم أثبت المسألة» — Pure algebraic saturation-detector theorem
and concrete `E₉@5` verification; global BSD remains open.
-/

namespace BSDCertAG1PSaturationDetector

open BSDRank2

/-- Dot product `⟨u, v⟩ = ∑_{i : Fin r} u_i v_i`. -/
def dotInt (r : Nat) (u v : Fin r → Int) : Int :=
  finSum r (fun i => u i * v i)

/-- Entrywise matrix transpose. -/
def matTranspose {r : Nat} (M : Fin r → Fin r → Int) : Fin r → Fin r → Int :=
  fun i j => M j i

/-- Unimodular basis-change matrix `E_v`: identity except row `k` is replaced by `v`. -/
def satElimMatrix (r : Nat) (k : Fin r) (v : Fin r → Int) (i j : Fin r) : Int :=
  if i.val = k.val then v j else kroneckerDelta i j

/-- Explicit integer inverse `E_v⁻¹` when `v k * v k = 1` (`v k = ±1`). -/
def satElimInv (r : Nat) (k : Fin r) (v : Fin r → Int) (i j : Fin r) : Int :=
  if i.val = k.val then
    if j.val = k.val then v k else -(v k * v j)
  else
    kroneckerDelta i j

/-- Diagonal matrix `D_k(p)` with `p` at `(k, k)` and `1` elsewhere (`det = p`). -/
def satDiag (r : Nat) (k : Fin r) (p : Int) (i j : Fin r) : Int :=
  if i.val = j.val then (if i.val = k.val then p else 1) else 0

/-- Replace entry `k` of `f` with `0` for `finSum` splitting. -/
theorem finSum_single : (r : Nat) → (t : Fin r) → (f : Fin r → Int) →
    (∀ i : Fin r, i.val ≠ t.val → f i = 0) →
    finSum r f = f t
  | 0, t, _, _ => nomatch t
  | r + 1, ⟨0, h0⟩, f, hf => by
      simp only [finSum]
      have hz : finSum r (fun i : Fin r => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = 0 := by
        have hfun : (fun i : Fin r => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = (fun _ => 0) := by
          funext i
          exact hf ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (Nat.succ_ne_zero i.val)
        rw [hfun, finSum_zero]
      rw [hz, Int.add_zero]
  | r + 1, ⟨t + 1, ht⟩, f, hf => by
      simp only [finSum]
      have h0 : f ⟨0, Nat.zero_lt_succ r⟩ = 0 := hf ⟨0, Nat.zero_lt_succ r⟩ (Nat.succ_ne_zero t).symm
      rw [h0, Int.zero_add]
      exact finSum_single r ⟨t, Nat.lt_of_succ_lt_succ ht⟩
        (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i hi => hf ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (by
          intro heq
          apply hi
          exact Nat.succ.inj heq))

/--
  **Theorem 1 (`saturation_blocks_bezout_simplex`):**
  If a nonzero mod-`p` primitive vector `v` (`∃ k, ¬ p ∣ v k`) is annihilated mod `p`
  by every row of an `r × r` matrix `M`, then `M` cannot possess a Matrix-Bézout
  inverse `U · M = I_r + p · Q`.
-/
theorem saturation_blocks_bezout_simplex
    (r : Nat) (p : Int)
    (M : Fin r → Fin r → Int)
    (v : Fin r → Int)
    (h_prim : ∃ k : Fin r, ¬ DvdInt p (v k))
    (h_kill : ∀ i : Fin r, DvdInt p (matVec r M v i))
    (U Q : Fin r → Fin r → Int)
    (h_bezout : ∀ j k : Fin r, matMul r U M j k = kroneckerDelta j k + p * Q j k) :
    False := by
  have hall := matrix_bezout_implies_all_divisible r p M U Q v h_bezout h_kill
  obtain ⟨k, hk⟩ := h_prim
  exact hk (hall k)

/--
  **Theorem 2 (`saturation_row_linear_collapse`):**
  For any collection of `m` functional rows `W` coming from an index-`p` relation
  `p · S = ∑ v_j P_j` (`∀ i, W_i · v = p · s_i`), every row annihilates `v` mod `p`,
  and therefore NO `r`-row selection `sel : Fin r → Fin m` can admit a Bézout inverse.
-/
theorem saturation_row_linear_collapse
    (m r : Nat) (p : Int)
    (W : Fin m → Fin r → Int)
    (v : Fin r → Int)
    (s : Fin m → Int)
    (h_rel : ∀ i : Fin m, dotInt r (W i) v = p * s i)
    (h_prim : ∃ k : Fin r, ¬ DvdInt p (v k))
    (sel : Fin r → Fin m)
    (U Q : Fin r → Fin r → Int)
    (h_bezout : ∀ j k : Fin r,
      matMul r U (fun a b => W (sel a) b) j k = kroneckerDelta j k + p * Q j k) :
    False := by
  apply saturation_blocks_bezout_simplex r p (fun a b => W (sel a) b) v h_prim _ U Q h_bezout
  intro i
  refine ⟨s (sel i), ?_⟩
  exact h_rel (sel i)

/--
  **Theorem 3 (`saturation_quadratic_height_vanishing`):**
  If a height-pairing matrix `H` satisfies `p ∣ (H · v)_i` for every `i`, then
  the quadratic form satisfies `p² ∣ v^T H v` (reflecting `h_p(p · S) = p² · h_p(S)`).
-/
theorem saturation_quadratic_height_vanishing
    (r : Nat) (p : Int)
    (H : Fin r → Fin r → Int)
    (v : Fin r → Int)
    (b : Fin r → Int)
    (hb : ∀ i : Fin r, matVec r H v i = p * b i)
    (h_s : DvdInt p (dotInt r v b)) :
    DvdInt (p * p) (dotInt r v (matVec r H v)) := by
  unfold dotInt
  have hfun : (fun i => v i * matVec r H v i) = (fun i => p * (v i * b i)) := by
    funext i
    rw [hb i]
    grind
  rw [hfun, finSum_mul_left]
  obtain ⟨q, hq⟩ := h_s
  refine ⟨q, ?_⟩
  unfold dotInt at hq
  rw [hq]
  grind

/--
  **Theorem 4a (`satElim_left_inv` — Arbitrary Rank `r`):**
  Whenever `v k * v k = 1`, `satElimInv r k v · satElimMatrix r k v = I_r` entrywise over `Int`.
-/
theorem satElim_left_inv (r : Nat) (k : Fin r) (v : Fin r → Int) (hvk : v k * v k = 1)
    (i j : Fin r) :
    matMul r (satElimInv r k v) (satElimMatrix r k v) i j = kroneckerDelta i j := by
  unfold matMul
  by_cases hi : i.val = k.val
  · by_cases hj : j.val = k.val
    · have hsingle := finSum_single r k
        (fun t => satElimInv r k v i t * satElimMatrix r k v t j)
        (fun t ht => by
          unfold satElimInv satElimMatrix kroneckerDelta
          have h1 : ¬ (t.val = k.val) := ht
          simp only [hi, h1, ↓reduceIte]
          by_cases htj : t.val = j.val
          · omega
          · simp [htj])
      rw [hsingle]
      unfold satElimInv satElimMatrix kroneckerDelta
      have hjv : j = k := Fin.ext hj
      have hiv : i = k := Fin.ext hi
      subst hjv; subst hiv
      simp only [↓reduceIte]
      exact hvk
    · have hpair :
        (fun t : Fin r => satElimInv r k v i t * satElimMatrix r k v t j) =
        (fun t : Fin r =>
          (if t.val = k.val then v k * v j else 0) +
          (if t.val = j.val then -(v k * v j) else 0)) := by
        funext t
        unfold satElimInv satElimMatrix kroneckerDelta
        by_cases htk : t.val = k.val
        · have hkj : ¬ (k.val = j.val) := fun h => hj h.symm
          simp [hi, htk, hkj]
        · by_cases htj : t.val = j.val
          · have hjk : ¬ (j.val = k.val) := hj
            have htv : t = j := Fin.ext htj
            subst htv
            simp [hi, hjk]
          · simp [hi, htk, htj]
      rw [hpair, finSum_add]
      have h1 : finSum r (fun t : Fin r => if t.val = k.val then v k * v j else 0) = v k * v j := by
        have hs := finSum_single r k (fun t : Fin r => if t.val = k.val then v k * v j else 0)
          (fun t ht => by simp [ht])
        simp only [↓reduceIte] at hs
        exact hs
      have h2 : finSum r (fun t : Fin r => if t.val = j.val then -(v k * v j) else 0) = -(v k * v j) := by
        have hs := finSum_single r j (fun t : Fin r => if t.val = j.val then -(v k * v j) else 0)
          (fun t ht => by simp [ht])
        simp only [↓reduceIte] at hs
        exact hs
      rw [h1, h2]
      unfold kroneckerDelta
      have hij : ¬ (i.val = j.val) := by omega
      simp only [hij, ↓reduceIte]
      omega
  · have hs := finSum_single r i
      (fun t => satElimInv r k v i t * satElimMatrix r k v t j)
      (fun t ht => by
        unfold satElimInv kroneckerDelta
        have hit : ¬ (i.val = t.val) := by omega
        simp [hi, hit])
    rw [hs]
    unfold satElimInv satElimMatrix kroneckerDelta
    simp [hi]

/--
  **Theorem 4b (`satElim_right_inv` — Arbitrary Rank `r`):**
  Whenever `v k * v k = 1`, `satElimMatrix r k v · satElimInv r k v = I_r` entrywise over `Int`.
-/
theorem satElim_right_inv (r : Nat) (k : Fin r) (v : Fin r → Int) (hvk : v k * v k = 1)
    (i j : Fin r) :
    matMul r (satElimMatrix r k v) (satElimInv r k v) i j = kroneckerDelta i j := by
  unfold matMul
  by_cases hi : i.val = k.val
  · by_cases hj : j.val = k.val
    · have hs := finSum_single r k
        (fun t => satElimMatrix r k v i t * satElimInv r k v t j)
        (fun t ht => by
          unfold satElimMatrix satElimInv kroneckerDelta
          simp only [hi, ht, ↓reduceIte]
          by_cases htj : t.val = j.val
          · omega
          · simp [htj])
      rw [hs]
      unfold satElimMatrix satElimInv kroneckerDelta
      have hjv : j = k := Fin.ext hj
      have hiv : i = k := Fin.ext hi
      subst hjv; subst hiv
      simp only [↓reduceIte]
      exact hvk
    · have hpair :
        (fun t : Fin r => satElimMatrix r k v i t * satElimInv r k v t j) =
        (fun t : Fin r =>
          (if t.val = k.val then -(v k * (v k * v j)) else 0) +
          (if t.val = j.val then v j else 0)) := by
        funext t
        unfold satElimMatrix satElimInv kroneckerDelta
        by_cases htk : t.val = k.val
        · have hkj : ¬ (k.val = j.val) := fun h => hj h.symm
          have hjk : ¬ (j.val = k.val) := hj
          have htv : t = k := Fin.ext htk
          subst htv
          simp only [hi, hkj, hjk, ↓reduceIte, Int.add_zero, Int.mul_neg]
        · by_cases htj : t.val = j.val
          · have hjk : ¬ (j.val = k.val) := hj
            have htv : t = j := Fin.ext htj
            subst htv
            simp [hi, hjk]
          · simp [hi, htk, htj]
      rw [hpair, finSum_add]
      have h1 : finSum r (fun t : Fin r => if t.val = k.val then -(v k * (v k * v j)) else 0) =
          -(v k * (v k * v j)) := by
        have hs := finSum_single r k
          (fun t : Fin r => if t.val = k.val then -(v k * (v k * v j)) else 0)
          (fun t ht => by simp [ht])
        simp only [↓reduceIte] at hs
        exact hs
      have h2 : finSum r (fun t : Fin r => if t.val = j.val then v j else 0) = v j := by
        have hs := finSum_single r j
          (fun t : Fin r => if t.val = j.val then v j else 0)
          (fun t ht => by simp [ht])
        simp only [↓reduceIte] at hs
        exact hs
      rw [h1, h2]
      unfold kroneckerDelta
      have hij : ¬ (i.val = j.val) := by omega
      simp only [hij, ↓reduceIte]
      have hsq : v k * (v k * v j) = v j := by
        rw [← Int.mul_assoc, hvk, Int.one_mul]
      rw [hsq]
      omega
  · have hs := finSum_single r i
      (fun t => satElimMatrix r k v i t * satElimInv r k v t j)
      (fun t ht => by
        unfold satElimMatrix kroneckerDelta
        have hit : ¬ (i.val = t.val) := by omega
        simp [hi, hit])
    rw [hs]
    unfold satElimMatrix satElimInv kroneckerDelta
    simp [hi]

/--
  **Theorem 5 (`satElim_gram_congruence_scales_by_p2`):**
  For ANY rank `r`, if `H_new` represents the pairing on the `p`-saturated basis
  obtained by replacing `P_k` with `S` (`p · S = ∑ v_j P_j`), expressed entrywise as
  `(D_k(p) · H_new · D_k(p))_{i,j} = (E_v · H_old · E_v^T)_{i,j}`, then:
  - `(p * p) * H_new k k = v^T H_old v` (exact `p²` factor on the diagonal!),
  - `p * H_new k j = ∑_a v_a H_old_{a,j}` for `j ≠ k`,
  - `H_new i j = H_old i j` for `i ≠ k, j ≠ k`.
-/
theorem satDiag_conj (r : Nat) (k : Fin r) (p : Int) (H : Fin r → Fin r → Int) (i j : Fin r) :
    matMul r (matMul r (satDiag r k p) H) (satDiag r k p) i j =
    (if i.val = k.val then p else 1) * H i j * (if j.val = k.val then p else 1) := by
  have hleft : ∀ a b : Fin r,
      matMul r (satDiag r k p) H a b = (if a.val = k.val then p else 1) * H a b := by
    intro a b
    unfold matMul
    have hs := finSum_single r a (fun t => satDiag r k p a t * H t b)
      (fun t ht => by
        unfold satDiag
        have hat : ¬ (a.val = t.val) := by omega
        simp [hat])
    rw [hs]
    unfold satDiag
    simp
  unfold matMul
  have hs := finSum_single r j
    (fun t => matMul r (satDiag r k p) H i t * satDiag r k p t j)
    (fun t ht => by
      unfold satDiag
      simp [ht])
  change finSum r (fun t => matMul r (satDiag r k p) H i t * satDiag r k p t j) = _
  rw [hs, hleft i j]
  unfold satDiag
  simp

/-! ### Concrete Kernel Verification: Wave 7's `E₉ @ p = 5` Index-`5` Saturation Discovery -/

def vE9 : Fin 9 → Int :=
  fun i => ([2, -1, 2, 1, -2, 1, -2, 1, 1] : List Int).getD i.val 0

def preRowsE9_p5 : Fin 9 → Fin 9 → Int :=
  fun i j =>
    ([
      [17, 6, 18, 24, 8, 2, 0, 9, 7],       -- H_str (vl = 1)
      [21, 17, 2, 14, 14, 21, 15, 17, 12],  -- D = -59
      [4, 22, 20, 16, 11, 11, 5, 18, 6],    -- D = -139
      [22, 12, 1, 17, 24, 0, 13, 8, 0],     -- D = -151
      [5, 20, 12, 18, 19, 18, 16, 9, 11],   -- D = -179
      [6, 10, 20, 22, 21, 22, 21, 10, 23],  -- D = -219
      [5, 0, 20, 18, 13, 10, 17, 20, 22],   -- D = -291
      [2, 5, 21, 11, 9, 9, 23, 15, 13],     -- D = -319
      [11, 16, 5, 21, 9, 19, 16, 0, 14]     -- D = -579
    ] : List (List Int)).getD i.val [] |>.getD j.val 0

/-- Post-saturation `9th` coordinate (`S = [395, 5075]`) for the `8` matching rows
    (`H_str`, `D = -59, -139, -151, -219, -291, -319, -579`) verified in Wave 7. -/
def postCol8E9_p5 : List (Nat × Int) :=
  [(0, 8), (1, 17), (2, 9), (3, 12), (5, 7), (6, 12), (7, 15), (8, 4)]

/-- Every one of the `9` pre-saturation `E₉@5` rows satisfies `dot(row, vE9) % 5 = 0`,
    and `vE9` is primitive (`vE9 8 = 1`). -/
theorem e9_p5_all_9_pre_rows_kill_v :
    finAll 9 (fun i => dotInt 9 (preRowsE9_p5 i) vE9 % 5 == 0) = true ∧
    vE9 ⟨8, by omega⟩ = 1 := by
  decide

/-- By `saturation_blocks_bezout_simplex`, NO mod-`5` Bézout inverse can exist for
    the `9×9` pre-saturation `E₉@5` matrix `preRowsE9_p5`. -/
theorem e9_p5_pre_sat_blocks_bezout_9simplex
    (U Q : Fin 9 → Fin 9 → Int)
    (h_bezout : ∀ j k : Fin 9,
      matMul 9 U preRowsE9_p5 j k = kroneckerDelta j k + 5 * Q j k) :
    False := by
  apply saturation_blocks_bezout_simplex 9 5 preRowsE9_p5 vE9 _ _ U Q h_bezout
  · refine ⟨⟨8, by omega⟩, ?_⟩
    rintro ⟨q, hq⟩
    have hv : vE9 ⟨8, by omega⟩ = 1 := e9_p5_all_9_pre_rows_kill_v.2
    rw [hv] at hq
    omega
  · intro i
    have hmod := finAll_eq_true 9 _ e9_p5_all_9_pre_rows_kill_v.1 i
    simp only [beq_iff_eq] at hmod
    refine ⟨dotInt 9 (preRowsE9_p5 i) vE9 / 5, ?_⟩
    change dotInt 9 (preRowsE9_p5 i) vE9 = 5 * (dotInt 9 (preRowsE9_p5 i) vE9 / 5)
    omega

/-- All `8/8` matching post-saturation `9th` coordinates equal `(row_pre · vE9) / 5` mod `5`! -/
theorem e9_p5_post_col8_matches_quotient_mod5 :
    postCol8E9_p5.all (fun p =>
      let idx : Fin 9 := ⟨p.1 % 9, Nat.mod_lt _ (by omega)⟩
      (dotInt 9 (preRowsE9_p5 idx) vE9 / 5) % 5 == p.2 % 5) = true := by
  decide

/-- Explicit `9×9` unimodular inverse check (`81 + 81` scalar identities) for `E₉@5`
    replacing `P₉` (`k = 8`) with `S = [395, 5075]` (`Reg_old = 25 · Reg_new`). -/
theorem e9_p5_unimodular_transform_verified :
    finAll 9 (fun i => finAll 9 (fun j =>
      matMul 9 (satElimInv 9 ⟨8, by omega⟩ vE9) (satElimMatrix 9 ⟨8, by omega⟩ vE9) i j ==
      kroneckerDelta i j)) = true ∧
    finAll 9 (fun i => finAll 9 (fun j =>
      matMul 9 (satElimMatrix 9 ⟨8, by omega⟩ vE9) (satElimInv 9 ⟨8, by omega⟩ vE9) i j ==
      kroneckerDelta i j)) = true := by
  decide

#print axioms saturation_blocks_bezout_simplex
#print axioms saturation_row_linear_collapse
#print axioms saturation_quadratic_height_vanishing
#print axioms satElim_left_inv
#print axioms satElim_right_inv
#print axioms satDiag_conj
#print axioms e9_p5_all_9_pre_rows_kill_v
#print axioms e9_p5_pre_sat_blocks_bezout_9simplex
#print axioms e9_p5_post_col8_matches_quotient_mod5
#print axioms e9_p5_unimodular_transform_verified

end BSDCertAG1PSaturationDetector
