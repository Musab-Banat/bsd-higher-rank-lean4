import BSDCert.StrongBSDScaleFreeWave40

/-!
# Wave 60: Cassels–Tate Alternating Pairing Square-Order Theorem (Pure Lean 4.36.0)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.

Proves **unconditionally** in pure Lean 4.36.0 Core (zero Mathlib) the classical theorem behind
the squareness of `|Sha(E/ℚ)|` (Cassels 1962, Tate 1962):
> **Every finite abelian group `G` equipped with a non-degenerate alternating bilinear pairing
> `e : G × G → ℤ/Mℤ` (`M > 0`) has perfect-square cardinality `|G| = s²`!**

Proof architecture (elementary arithmetic + strong induction on `|G|` and `M`, zero Sylow,
zero Lagrange, zero Mathlib):
1. `FinAbGroup α` (explicit `Nodup` exhaustive carrier list) + `AltPairing G M` (skew-symmetry
   and `M • z = 0` deduced from non-degeneracy).
2. `hyperbolic_split_step`: for `x ∈ G` of exact order `m > 1` with `∀ z, m • z = 0`, produces
   `y₀ ∈ G` with `M = m · g`, `e x y₀ = g`, and orthogonal direct sum `G = ⟨x, y₀⟩ ⊕ H⊥`
   (`|G| = m² · |H⊥|`).
3. `alt_pairing_pexp_card_is_square`: strong induction on `|G|` for any `p`-power exponent group.
4. `alt_pairing_card_is_square`: **unconditional for ALL `FinAbGroup` and ALL `M > 0`** via
   Bézout primary splitting (`M = p^a · r`, `gcd(p^a, r) = 1`, `G = G_p ⊕ G_r` orthogonally).
5. `strongBSD_parity_pinch_from_cassels_pairing`: replaces bare `shaOrder = s²` hypothesis in
   Strong BSD parity pinch directly by the existence of an alternating pairing on `Sha`.
6. `sha4_klein_alt_pairing_verified`: kernel-verified symplectic pairing on `(ℤ/2ℤ)²`.

Honesty Gate: «لم أثبت المسألة» — Strong BSD over `Q` for general non-CM `r ≥ 2` remains open.
-/

namespace BSDCertCasselsTateWave60

open BSDCertScaleFree

/-! ## 1. Modular Arithmetic & Bézout Helpers -/

private theorem mod_add_cancel {M a b : Nat} (ha : a < M) (hb : b < M) (h : (a + b) % M = a) :
    b = 0 := by
  by_cases hlt : a + b < M
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · have hsub : (a + b) % M = a + b - M := by
      have heq : a + b = M + (a + b - M) := by omega
      calc (a + b) % M = (M + (a + b - M)) % M := by rw [← heq]
        _ = (a + b - M) % M := Nat.add_mod_left M _
        _ = a + b - M := Nat.mod_eq_of_lt (by omega)
    rw [hsub] at h; omega

private theorem mod_add_eq_zero_unique {M a b c : Nat} (ha : a < M) (hb : b < M) (hc : c < M)
    (h1 : (a + b) % M = 0) (h2 : (a + c) % M = 0) : b = c := by
  have case_eq : ∀ x, x < M → (a + x) % M = 0 → x = if a = 0 then 0 else M - a := by
    intro x hx hax
    by_cases ha0 : a = 0
    · subst ha0; simp only [Nat.zero_add, Nat.mod_eq_of_lt hx] at hax; simpa using hax
    · have hge : M ≤ a + x := by
        by_cases hlt : a + x < M
        · rw [Nat.mod_eq_of_lt hlt] at hax; omega
        · omega
      have hsub : (a + x) % M = a + x - M := by
        have heq : a + x = M + (a + x - M) := by omega
        calc (a + x) % M = (M + (a + x - M)) % M := by rw [← heq]
          _ = (a + x - M) % M := Nat.add_mod_left M _
          _ = a + x - M := Nat.mod_eq_of_lt (by omega)
      rw [hsub] at hax; simp [ha0]; omega
  rw [case_eq b hb h1, case_eq c hc h2]

private theorem mod_add_eq_zero_of_left_zero {M a b : Nat} (hb : b < M)
    (ha : a = 0) (h : (a + b) % M = 0) : b = 0 := by
  rw [ha, Nat.zero_add, Nat.mod_eq_of_lt hb] at h; exact h

private theorem bezout_nat (a b : Nat) :
    ∃ x y : Int, x * (a : Int) + y * (b : Int) = (Nat.gcd a b : Int) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha; exact ⟨0, 1, by simp [Nat.gcd_zero_left]⟩
    · have hmod : b % a < a := Nat.mod_lt b (Nat.pos_of_ne_zero ha)
      rcases ih (b % a) hmod a with ⟨x, y, hxy⟩
      have hgcd : Nat.gcd (b % a) a = Nat.gcd a b := (Nat.gcd_rec a b).symm
      rw [hgcd] at hxy
      have hdiv : (b : Int) = (b / a : Nat) * (a : Int) + (b % a : Nat) := by
        have h := Nat.div_add_mod b a
        have : (a : Int) * (b / a : Nat) + (b % a : Nat) = (b : Int) := by exact_mod_cast h
        grind
      refine ⟨y - x * (b / a : Nat), x, ?_⟩
      have heq : (y - x * (b / a : Nat)) * (a : Int) + x * (b : Int) =
                 x * (b % a : Nat) + y * (a : Int) := by rw [hdiv]; grind
      rw [heq, hxy]

private theorem int_mod_nat_eq {M : Nat} (hM : 0 < M) (u : Int) :
    ∃ r : Nat, (M : Int) ∣ ((r : Int) - u) := by
  refine ⟨(u % (M : Int)).toNat, ?_⟩
  have h1 : 0 ≤ u % (M : Int) := Int.emod_nonneg u (by omega)
  have h2 : (((u % (M : Int)).toNat : Nat) : Int) = u % (M : Int) := Int.toNat_of_nonneg h1
  rw [h2]
  have h3 := Int.mul_ediv_add_emod u (M : Int)
  exact ⟨-(u / (M : Int)), by grind⟩

private theorem bezout_pair_mod {g v M : Nat} (hM : 0 < M) :
    ∃ r1 r2 : Nat, (r1 * g + r2 * v) % M = Nat.gcd g v % M := by
  rcases bezout_nat g v with ⟨x, y, hxy⟩
  rcases int_mod_nat_eq hM x with ⟨r1, k1, hk1⟩
  rcases int_mod_nat_eq hM y with ⟨r2, k2, hk2⟩
  refine ⟨r1, r2, ?_⟩
  have hdiff : ((r1 * g + r2 * v : Nat) : Int) = (Nat.gcd g v : Int) + (M : Int) * (k1 * g + k2 * v) := by
    have : ((r1 : Int) * g + (r2 : Int) * v) - (x * g + y * v) =
           ((r1 : Int) - x) * g + ((r2 : Int) - y) * v := by grind
    rw [hk1, hk2] at this
    rw [hxy] at this
    push_cast
    grind
  have hmod := congrArg (fun t : Int => t % (M : Int)) hdiff
  rw [Int.add_mul_emod_self_left] at hmod
  omega

private theorem bezout_comb_mod_eq {a b M : Nat} (hM : 0 < M) :
    ∃ r1 r2 : Nat, (r1 * a + r2 * b) % M = Nat.gcd a b % M :=
  bezout_pair_mod hM

/-! ## 2. Finite Abelian Groups & Alternating Pairings -/

structure FinAbGroup (α : Type) where
  elems : List α
  nodup : elems.Nodup
  mem_all : ∀ x : α, x ∈ elems
  zero : α
  add : α → α → α
  neg : α → α
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero

namespace FinAbGroup

variable {α : Type} (G : FinAbGroup α)

def card : Nat := G.elems.length

def nsmul : Nat → α → α
  | 0, _ => G.zero
  | n + 1, x => G.add x (nsmul n x)

theorem add_zero (x : α) : G.add x G.zero = x := by rw [G.add_comm, G.zero_add]
theorem neg_add (x : α) : G.add (G.neg x) x = G.zero := by rw [G.add_comm, G.add_neg]

theorem add_left_cancel {x y z : α} (h : G.add x y = G.add x z) : y = z := by
  have h1 := congrArg (G.add (G.neg x)) h
  simp only [← G.add_assoc, G.neg_add, G.zero_add] at h1
  exact h1

theorem neg_zero : G.neg G.zero = G.zero := by
  apply G.add_left_cancel (x := G.zero); rw [G.add_neg, G.zero_add]

theorem nsmul_zero (n : Nat) : G.nsmul n G.zero = G.zero := by
  induction n with
  | zero => rfl
  | succ k ih => unfold nsmul; rw [ih, G.zero_add]

theorem nsmul_add (n : Nat) (x y : α) :
    G.nsmul n (G.add x y) = G.add (G.nsmul n x) (G.nsmul n y) := by
  induction n with
  | zero => unfold nsmul; rw [G.zero_add]
  | succ k ih =>
    unfold nsmul
    rw [ih]
    calc G.add (G.add x y) (G.add (G.nsmul k x) (G.nsmul k y))
        = G.add x (G.add y (G.add (G.nsmul k x) (G.nsmul k y))) := G.add_assoc _ _ _
      _ = G.add x (G.add (G.nsmul k x) (G.add y (G.nsmul k y))) := by
            congr 1; rw [← G.add_assoc y, G.add_comm y (G.nsmul k x), G.add_assoc]
      _ = G.add (G.add x (G.nsmul k x)) (G.add y (G.nsmul k y)) := (G.add_assoc _ _ _).symm

theorem nsmul_add_nat (m n : Nat) (x : α) :
    G.nsmul (m + n) x = G.add (G.nsmul m x) (G.nsmul n x) := by
  induction m with
  | zero => simp [nsmul, G.zero_add]
  | succ k ih =>
    rw [Nat.succ_add]
    change G.add x (G.nsmul (k + n) x) = G.add (G.add x (G.nsmul k x)) (G.nsmul n x)
    rw [ih, G.add_assoc]

theorem nsmul_mul (m n : Nat) (x : α) :
    G.nsmul (m * n) x = G.nsmul m (G.nsmul n x) := by
  induction m with
  | zero => simp [nsmul]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm, G.nsmul_add_nat, ih]
    rfl

theorem neg_add_dist (x y : α) : G.neg (G.add x y) = G.add (G.neg x) (G.neg y) := by
  apply G.add_left_cancel (x := G.add x y)
  rw [G.add_neg]
  symm
  calc G.add (G.add x y) (G.add (G.neg x) (G.neg y))
      = G.add x (G.add y (G.add (G.neg x) (G.neg y))) := G.add_assoc _ _ _
    _ = G.add x (G.add (G.neg x) (G.add y (G.neg y))) := by
          congr 1; rw [← G.add_assoc y, G.add_comm y (G.neg x), G.add_assoc]
    _ = G.add x (G.add (G.neg x) G.zero) := by rw [G.add_neg]
    _ = G.add x (G.neg x) := by rw [G.add_zero]
    _ = G.zero := G.add_neg x

theorem nsmul_neg (n : Nat) (x : α) : G.nsmul n (G.neg x) = G.neg (G.nsmul n x) := by
  induction n with
  | zero => unfold nsmul; exact G.neg_zero.symm
  | succ k ih => unfold nsmul; rw [ih, G.neg_add_dist]

theorem nsmul_mod_eq (m n : Nat) (x : α) (hm : G.nsmul m x = G.zero) :
    G.nsmul n x = G.nsmul (n % m) x := by
  calc G.nsmul n x
      = G.nsmul (m * (n / m) + n % m) x := by rw [Nat.div_add_mod]
    _ = G.add (G.nsmul (m * (n / m)) x) (G.nsmul (n % m) x) := G.nsmul_add_nat _ _ _
    _ = G.add (G.nsmul (n / m) (G.nsmul m x)) (G.nsmul (n % m) x) := by rw [Nat.mul_comm, G.nsmul_mul]
    _ = G.nsmul (n % m) x := by rw [hm, G.nsmul_zero, G.zero_add]

theorem card_pos : 0 < G.card := by
  unfold card
  have h := G.mem_all G.zero
  cases he : G.elems with
  | nil => simp [he] at h
  | cons _ _ => simp

end FinAbGroup

structure AltPairing {α : Type} (G : FinAbGroup α) (M : Nat) where
  hM : 0 < M
  e : α → α → Nat
  lt_M : ∀ x y, e x y < M
  alt : ∀ x, e x x = 0
  add_left : ∀ x1 x2 y, e (G.add x1 x2) y = (e x1 y + e x2 y) % M
  add_right : ∀ x y1 y2, e x (G.add y1 y2) = (e x y1 + e x y2) % M
  nondeg : ∀ x, x ≠ G.zero → ∃ y, e x y ≠ 0

namespace AltPairing

variable {α : Type} {G : FinAbGroup α} {M : Nat} (P : AltPairing G M)

theorem zero_left (y : α) : P.e G.zero y = 0 := by
  have h := P.add_left G.zero G.zero y
  rw [G.zero_add] at h
  exact mod_add_cancel (P.lt_M G.zero y) (P.lt_M G.zero y) h.symm

theorem zero_right (x : α) : P.e x G.zero = 0 := by
  have h := P.add_right x G.zero G.zero
  rw [G.zero_add] at h
  exact mod_add_cancel (P.lt_M x G.zero) (P.lt_M x G.zero) h.symm

theorem skew (x y : α) : (P.e x y + P.e y x) % M = 0 := by
  have h0 := P.alt (G.add x y)
  rw [P.add_left, P.add_right, P.add_right, P.alt x, P.alt y] at h0
  rw [Nat.zero_add, Nat.mod_eq_of_lt (P.lt_M x y), Nat.add_zero, Nat.mod_eq_of_lt (P.lt_M y x)] at h0
  exact h0

theorem nsmul_left (n : Nat) (x y : α) :
    P.e (G.nsmul n x) y = (n * P.e x y) % M := by
  induction n with
  | zero => simp [FinAbGroup.nsmul, P.zero_left]
  | succ k ih =>
    unfold FinAbGroup.nsmul
    rw [P.add_left, ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; grind

theorem nsmul_right (n : Nat) (x y : α) :
    P.e x (G.nsmul n y) = (n * P.e x y) % M := by
  induction n with
  | zero => simp [FinAbGroup.nsmul, P.zero_right]
  | succ k ih =>
    unfold FinAbGroup.nsmul
    rw [P.add_right, ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; grind

theorem neg_left (x y : α) : (P.e (G.neg x) y + P.e x y) % M = 0 := by
  have h := P.add_left (G.neg x) x y
  rw [G.neg_add, P.zero_left] at h; exact h.symm

theorem neg_left_eq_right (x y : α) : P.e (G.neg x) y = P.e y x :=
  mod_add_eq_zero_unique (P.lt_M x y) (P.lt_M (G.neg x) y) (P.lt_M y x)
    (by rw [Nat.add_comm]; exact P.neg_left x y) (P.skew x y)

theorem neg_right_eq_left (x y : α) : P.e x (G.neg y) = P.e y x := by
  have h := P.add_right x (G.neg y) y
  rw [G.neg_add, P.zero_right] at h
  exact mod_add_eq_zero_unique (P.lt_M x y) (P.lt_M x (G.neg y)) (P.lt_M y x)
    (by rw [Nat.add_comm]; exact h.symm) (P.skew x y)

theorem M_nsmul_eq_zero {α : Type} {G : FinAbGroup α} {M : Nat} (P : AltPairing G M) (z : α) :
    G.nsmul M z = G.zero := by
  by_cases h : G.nsmul M z = G.zero
  · exact h
  · rcases P.nondeg _ h with ⟨y, hy⟩
    rw [P.nsmul_left, Nat.mul_mod_right] at hy
    exact absurd rfl hy

end AltPairing

/-! ## 3. Pure-Core List Cardinality & Subgroup Constructors -/

private theorem nodup_sub_len {β : Type} [DecidableEq β] :
    ∀ (s t : List β), s.Nodup → (∀ b, b ∈ s → b ∈ t) → s.length ≤ t.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, t, hs, hst => by
    have ⟨hx, hxs⟩ := List.nodup_cons.mp hs
    have hxt : x ∈ t := hst x (by simp)
    have hrec := nodup_sub_len xs (t.erase x) hxs (fun b hb =>
      (List.mem_erase_of_ne (fun (heq : b = x) => hx (heq ▸ hb))).mpr (hst b (by simp [hb])))
    have hlen : (t.erase x).length + 1 = t.length := by
      have hpos : 0 < t.length := List.length_pos_of_mem hxt
      rw [List.length_erase_of_mem hxt]; omega
    simp only [List.length_cons]; omega

private theorem nodup_bij_length {α β : Type} [DecidableEq α] [DecidableEq β]
    (l1 : List α) (l2 : List β) (f : α → β)
    (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hinj : ∀ a b, a ∈ l1 → b ∈ l1 → f a = f b → a = b)
    (hsub : ∀ a, a ∈ l1 → f a ∈ l2)
    (hsurj : ∀ b, b ∈ l2 → ∃ a, a ∈ l1 ∧ f a = b) :
    l1.length = l2.length := by
  have map_nd : ∀ (u : List α), u.Nodup →
      (∀ a b, a ∈ u → b ∈ u → f a = f b → a = b) → (u.map f).Nodup := by
    intro u
    induction u with
    | nil => intro _ _; exact List.nodup_nil
    | cons x xs ih =>
      intro hu hi
      have ⟨hx, hxs⟩ := List.nodup_cons.mp hu
      refine List.nodup_cons.mpr ⟨?_, ih hxs (fun a b ha hb => hi a b (by simp [ha]) (by simp [hb]))⟩
      intro hm
      rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
      exact hx ((hi y x (by simp [hy]) (by simp) hfy) ▸ hy)
  have hle1 : (l1.map f).length ≤ l2.length :=
    nodup_sub_len (l1.map f) l2 (map_nd l1 h1 hinj) (fun b hb => by
      rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩; exact hsub a ha)
  have hle2 : l2.length ≤ (l1.map f).length :=
    nodup_sub_len l2 (l1.map f) h2 (fun b hb => by
      rcases hsurj b hb with ⟨a, ha, rfl⟩; exact List.mem_map.mpr ⟨a, ha, rfl⟩)
  simp only [List.length_map] at hle1 hle2; omega

private theorem nodup_product {α β : Type} :
    ∀ (la : List α) (lb : List β), la.Nodup → lb.Nodup →
    (la.flatMap (fun a => lb.map (fun b => (a, b)))).Nodup
  | [], _, _, _ => List.nodup_nil
  | a :: as, lb, hla, hlb => by
    have ⟨ha, has⟩ := List.nodup_cons.mp hla
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, nodup_product as lb has hlb, ?_⟩
    · induction lb with
      | nil => exact List.nodup_nil
      | cons b bs ih =>
        have ⟨hb, hbs⟩ := List.nodup_cons.mp hlb
        refine List.nodup_cons.mpr ⟨?_, ih hbs⟩
        intro hm
        rcases List.mem_map.mp hm with ⟨b', hb', heq⟩
        exact hb ((Prod.mk.inj heq).2 ▸ hb')
    · intro p hp1 q hp2 heq_pq
      subst heq_pq
      rcases List.mem_map.mp hp1 with ⟨b, _, rfl⟩
      rcases List.mem_flatMap.mp hp2 with ⟨a', ha', hp2'⟩
      rcases List.mem_map.mp hp2' with ⟨b', _, heq⟩
      exact ha ((Prod.mk.inj heq).1.symm ▸ ha')

private theorem length_product {α β : Type} :
    ∀ (la : List α) (lb : List β),
    (la.flatMap (fun a => lb.map (fun b => (a, b)))).length = la.length * lb.length
  | [], _ => by simp
  | _ :: as, lb => by
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
               length_product as lb, Nat.succ_mul]
    omega

private theorem mem_product {α β : Type} {la : List α} {lb : List β} {a : α} {b : β} :
    (a, b) ∈ la.flatMap (fun x => lb.map (fun y => (x, y))) ↔ a ∈ la ∧ b ∈ lb := by
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨x, hx, y, hy, rfl, rfl⟩; exact ⟨hx, hy⟩
  · rintro ⟨ha, hb⟩; exact ⟨a, ha, b, hb, rfl, rfl⟩

private def subtypeElems {α : Type} (G : FinAbGroup α) (S : α → Prop) [DecidablePred S] :
    List { z : α // S z } :=
  G.elems.filterMap (fun z => if h : S z then some ⟨z, h⟩ else none)

private theorem mem_subtypeElems {α : Type} (G : FinAbGroup α) (S : α → Prop) [DecidablePred S]
    (u : { z : α // S z }) : u ∈ subtypeElems G S := by
  unfold subtypeElems
  rw [List.mem_filterMap]
  exact ⟨u.val, G.mem_all u.val, by simp [u.property]⟩

private theorem nodup_subtypeElems {α : Type} (G : FinAbGroup α)
    (S : α → Prop) [DecidablePred S] : (subtypeElems G S).Nodup := by
  unfold subtypeElems
  have aux : ∀ l : List α, l.Nodup →
      List.Nodup (l.filterMap (fun z => if h : S z then some (Subtype.mk z h) else none)) := by
    intro l
    induction l with
    | nil => intro _; simp [List.filterMap]
    | cons x xs ih =>
      intro hl
      have ⟨hx, hxs⟩ := List.nodup_cons.mp hl
      simp only [List.filterMap_cons]
      by_cases hSx : S x
      · simp only [dite_eq_left hSx]
        refine List.nodup_cons.mpr ⟨?_, ih hxs⟩
        intro hm
        rcases List.mem_filterMap.mp hm with ⟨y, hy, hfy⟩
        by_cases hSy : S y
        · simp only [dite_eq_left hSy] at hfy
          have heq : y = x := congrArg Subtype.val (Option.some.inj hfy)
          exact hx (heq ▸ hy)
        · simp only [dite_eq_right hSy] at hfy; cases hfy
      · simp only [dite_eq_right hSx]; exact ih hxs
  exact aux G.elems G.nodup

private def mkSubgroup {α : Type} (G : FinAbGroup α)
    (S : α → Prop) [DecidablePred S]
    (h0 : S G.zero)
    (hadd : ∀ x y, S x → S y → S (G.add x y))
    (hneg : ∀ x, S x → S (G.neg x)) : FinAbGroup { z : α // S z } where
  elems := subtypeElems G S
  nodup := nodup_subtypeElems G S
  mem_all := mem_subtypeElems G S
  zero := ⟨G.zero, h0⟩
  add x y := ⟨G.add x.val y.val, hadd x.val y.val x.property y.property⟩
  neg x := ⟨G.neg x.val, hneg x.val x.property⟩
  add_assoc x y z := Subtype.ext (G.add_assoc x.val y.val z.val)
  add_comm x y := Subtype.ext (G.add_comm x.val y.val)
  zero_add x := Subtype.ext (G.zero_add x.val)
  add_neg x := Subtype.ext (G.add_neg x.val)

private theorem mkSubgroup_nsmul_val {α : Type} (G : FinAbGroup α)
    (S : α → Prop) [DecidablePred S] (h0 hadd hneg) (n : Nat) (u : { z : α // S z }) :
    ((mkSubgroup G S h0 hadd hneg).nsmul n u).val = G.nsmul n u.val := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change G.add u.val (((mkSubgroup G S h0 hadd hneg).nsmul k u).val) = G.add u.val (G.nsmul k u.val)
    rw [ih]

/-! ## 4. Hyperbolic-Plane Splitting (`|G| = m² · |H⊥|`) -/

private theorem exists_gcd_achiever {α : Type} {G : FinAbGroup α} {M : Nat}
    (P : AltPairing G M) (x : α) (L : List α) :
    ∀ acc : Nat, (∃ y0 : α, P.e x y0 = acc % M) →
    ∃ y : α, P.e x y = (L.foldl (fun a z => Nat.gcd a (P.e x z)) acc) % M := by
  induction L with
  | nil => intro acc h0; exact h0
  | cons z zs ih =>
    intro acc ⟨y0, hy0⟩
    simp only [List.foldl_cons]
    apply ih
    rcases bezout_pair_mod (g := acc) (v := P.e x z) P.hM with ⟨r1, r2, hr⟩
    refine ⟨G.add (G.nsmul r1 y0) (G.nsmul r2 z), ?_⟩
    rw [P.add_right, P.nsmul_right, P.nsmul_right, hy0]
    have hmod : ((r1 * (acc % M)) % M + (r2 * P.e x z) % M) % M =
                (r1 * acc + r2 * P.e x z) % M := by simp [Nat.add_mod, Nat.mul_mod]
    rw [hmod, hr]

private theorem gcd_foldl_dvd_acc {α : Type} (f : α → Nat) :
    ∀ (L : List α) (acc : Nat), L.foldl (fun a z => Nat.gcd a (f z)) acc ∣ acc
  | [], _ => Nat.dvd_refl _
  | z :: zs, acc => by
    simp only [List.foldl_cons]
    exact Nat.dvd_trans (gcd_foldl_dvd_acc f zs (Nat.gcd acc (f z))) (Nat.gcd_dvd_left _ _)

private theorem gcd_foldl_dvd_mem {α : Type} (f : α → Nat) :
    ∀ (L : List α) (acc : Nat) (z : α), z ∈ L → L.foldl (fun a w => Nat.gcd a (f w)) acc ∣ f z
  | [], _, _, hz => by simp at hz
  | w :: ws, acc, z, hz => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hz with rfl | hmem
    · exact Nat.dvd_trans (gcd_foldl_dvd_acc f ws (Nat.gcd acc (f z))) (Nat.gcd_dvd_right _ _)
    · exact gcd_foldl_dvd_mem f ws (Nat.gcd acc (f w)) z hmem

/-- **Theorem 1 (Orthogonal Hyperbolic-Plane Splitting: `|G| = m² · |H⊥|`):** -/
theorem hyperbolic_split_step {α : Type} [DecidableEq α] {G : FinAbGroup α} {M : Nat}
    (P : AltPairing G M) (x : α) (m : Nat) (hm : 1 < m)
    (hx_kill : G.nsmul m x = G.zero)
    (hx_min : ∀ d, 0 < d → G.nsmul d x = G.zero → m ∣ d)
    (hexp : ∀ z, G.nsmul m z = G.zero) :
    ∃ (y0 : α),
      let S := fun z : α => P.e x z = 0 ∧ P.e y0 z = 0
      ∃ (Hperp : FinAbGroup { z : α // S z }) (_ : AltPairing Hperp M),
        G.card = m * m * Hperp.card ∧
        Hperp.zero.val = G.zero ∧
        (∀ u v, (Hperp.add u v).val = G.add u.val v.val) := by
  let g := G.elems.foldl (fun a z => Nat.gcd a (P.e x z)) M
  have hg_dvd_M : g ∣ M := gcd_foldl_dvd_acc (fun z => P.e x z) G.elems M
  have hg_dvd_e : ∀ z : α, g ∣ P.e x z :=
    fun z => gcd_foldl_dvd_mem (fun w => P.e x w) G.elems M z (G.mem_all z)
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_M P.hM
  rcases hg_dvd_M with ⟨d, hMd⟩
  have hd_pos : 0 < d := by
    by_cases h0 : d = 0
    · rw [h0, Nat.mul_zero] at hMd; have := P.hM; omega
    · omega
  rcases exists_gcd_achiever P x G.elems M ⟨G.zero, by simp [P.zero_right]⟩ with ⟨y0, hy0⟩
  have hdx_zero : G.nsmul d x = G.zero := by
    by_cases h : G.nsmul d x = G.zero
    · exact h
    · rcases P.nondeg _ h with ⟨z, hz⟩
      rw [P.nsmul_left] at hz
      rcases hg_dvd_e z with ⟨k, hk⟩
      have hdvd : M ∣ d * P.e x z := by
        exact ⟨k, by
          calc d * P.e x z = d * (g * k) := by rw [hk]
            _ = (g * d) * k := by grind
            _ = M * k := by rw [← hMd]⟩
      exact absurd (Nat.mod_eq_zero_of_dvd hdvd) hz
  have hm_dvd_d : m ∣ d := hx_min d hd_pos hdx_zero
  have hd_dvd_m : d ∣ m := by
    have hme : (m * P.e x y0) % M = 0 := by
      have := P.nsmul_left m x y0; rw [hx_kill, P.zero_left] at this; exact this.symm
    rw [hy0] at hme
    have hme' : (m * g) % M = 0 := by
      have h1 : (m * (g % M)) % M = (m * g) % M := by simp [Nat.mul_mod]
      rw [← h1]; exact hme
    rcases Nat.dvd_of_mod_eq_zero hme' with ⟨q, hq⟩
    have hgd : g * d ∣ g * m := by
      rw [← hMd]; exact ⟨q, by rw [Nat.mul_comm g m]; exact hq⟩
    exact (Nat.mul_dvd_mul_iff_left hg_pos).mp hgd
  have hd_eq_m : d = m := Nat.dvd_antisymm hd_dvd_m hm_dvd_d
  have hM_eq : M = m * g := by rw [hMd, hd_eq_m, Nat.mul_comm]
  have hg_lt_M : g < M := by
    rw [hM_eq]; simpa using Nat.mul_lt_mul_of_pos_right hm hg_pos
  have hexy0 : P.e x y0 = g := by rw [hy0, Nat.mod_eq_of_lt hg_lt_M]
  have hg_dvd_zy0 : ∀ z : α, g ∣ P.e z y0 := by
    intro z
    have h0 : (m * P.e z y0) % M = 0 := by
      have := P.nsmul_left m z y0; rw [hexp z, P.zero_left] at this; exact this.symm
    rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q, hq⟩
    have hmul : m * P.e z y0 = m * (g * q) := by
      calc m * P.e z y0 = M * q := hq
        _ = (m * g) * q := by rw [hM_eq]
        _ = m * (g * q) := by grind
    exact ⟨q, Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) hmul⟩
  let S : α → Prop := fun z => P.e x z = 0 ∧ P.e y0 z = 0
  have hS0 : S G.zero := ⟨P.zero_right x, P.zero_right y0⟩
  have hSadd : ∀ u v, S u → S v → S (G.add u v) := fun u v hu hv =>
    ⟨by rw [P.add_right, hu.1, hv.1]; simp,
     by rw [P.add_right, hu.2, hv.2]; simp⟩
  have hSneg : ∀ u, S u → S (G.neg u) := fun u hu =>
    ⟨by rw [P.neg_right_eq_left]; exact mod_add_eq_zero_of_left_zero (P.lt_M u x) hu.1 (P.skew x u),
     by rw [P.neg_right_eq_left]; exact mod_add_eq_zero_of_left_zero (P.lt_M u y0) hu.2 (P.skew y0 u)⟩
  let Hperp : FinAbGroup { z : α // S z } := mkSubgroup G S hS0 hSadd hSneg
  have hdecomp : ∀ z : α, ∃ (a b : Fin m) (w : { u : α // S u }),
      G.add (G.add (G.nsmul a.val x) (G.nsmul b.val y0)) w.val = z := by
    intro z
    rcases hg_dvd_zy0 z with ⟨a0, ha0⟩
    rcases hg_dvd_e z with ⟨b0, hb0⟩
    have ha_lt : a0 < m := by
      have hlt := P.lt_M z y0; rw [ha0, hM_eq] at hlt
      exact Nat.lt_of_mul_lt_mul_right (by rw [Nat.mul_comm a0 g] at *; exact hlt)
    have hb_lt : b0 < m := by
      have hlt := P.lt_M x z; rw [hb0, hM_eq] at hlt
      exact Nat.lt_of_mul_lt_mul_right (by rw [Nat.mul_comm b0 g] at *; exact hlt)
    let h := G.add (G.nsmul a0 x) (G.nsmul b0 y0)
    let w := G.add z (G.neg h)
    have hhw : G.add h w = z := by
      dsimp only [w]
      rw [← G.add_assoc, G.add_comm h z, G.add_assoc, G.add_neg, G.add_zero]
    have hxw : P.e x w = 0 := by
      have hsum := congrArg (P.e x) hhw
      rw [P.add_right] at hsum
      have hxh : P.e x h = P.e x z := by
        dsimp only [h]
        rw [P.add_right, P.nsmul_right, P.nsmul_right, P.alt x, hexy0, hb0]
        simp only [Nat.mul_zero, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
        have hlt := P.lt_M x z; rw [hb0] at hlt
        rw [Nat.mul_comm b0 g, Nat.mod_eq_of_lt hlt]
      rw [hxh] at hsum
      exact mod_add_cancel (P.lt_M x z) (P.lt_M x w) hsum
    have hy0w : P.e y0 w = 0 := by
      have hsum := congrArg (fun u => P.e u y0) hhw
      rw [P.add_left] at hsum
      have hhy : P.e h y0 = P.e z y0 := by
        dsimp only [h]
        rw [P.add_left, P.nsmul_left, P.nsmul_left, P.alt y0, hexy0, ha0]
        simp only [Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
        have hlt := P.lt_M z y0; rw [ha0] at hlt
        rw [Nat.mul_comm a0 g, Nat.mod_eq_of_lt hlt]
      rw [hhy] at hsum
      have hwy : P.e w y0 = 0 := mod_add_cancel (P.lt_M z y0) (P.lt_M w y0) hsum
      exact mod_add_eq_zero_of_left_zero (P.lt_M y0 w) hwy (P.skew w y0)
    exact ⟨⟨a0, ha_lt⟩, ⟨b0, hb_lt⟩, ⟨w, hxw, hy0w⟩, hhw⟩
  have hinj : ∀ (t1 t2 : (Fin m × Fin m) × { u : α // S u }),
      G.add (G.add (G.nsmul t1.1.1.val x) (G.nsmul t1.1.2.val y0)) t1.2.val =
      G.add (G.add (G.nsmul t2.1.1.val x) (G.nsmul t2.1.2.val y0)) t2.2.val →
      t1 = t2 := by
    rintro ⟨⟨a1, b1⟩, w1⟩ ⟨⟨a2, b2⟩, w2⟩ heq
    have hx_eq := congrArg (P.e x) heq
    simp only [P.add_right, P.nsmul_right, P.alt x, hexy0, w1.property.1, w2.property.1,
               Nat.mul_zero, Nat.zero_mod, Nat.zero_add, Nat.add_zero, Nat.mod_mod] at hx_eq
    have hb_eq : b1 = b2 := by
      apply Fin.ext
      rw [Nat.mod_eq_of_lt (by rw [hM_eq]; exact Nat.mul_lt_mul_of_pos_right b1.isLt hg_pos),
          Nat.mod_eq_of_lt (by rw [hM_eq]; exact Nat.mul_lt_mul_of_pos_right b2.isLt hg_pos)] at hx_eq
      exact Nat.eq_of_mul_eq_mul_right hg_pos hx_eq
    subst hb_eq
    have hy_eq := congrArg (fun u => P.e u y0) heq
    have hwy1 : P.e w1.val y0 = 0 :=
      mod_add_eq_zero_of_left_zero (P.lt_M w1.val y0) w1.property.2 (P.skew y0 w1.val)
    have hwy2 : P.e w2.val y0 = 0 :=
      mod_add_eq_zero_of_left_zero (P.lt_M w2.val y0) w2.property.2 (P.skew y0 w2.val)
    simp only [P.add_left, P.nsmul_left, P.alt y0, hexy0, hwy1, hwy2,
               Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod] at hy_eq
    have ha_eq : a1 = a2 := by
      apply Fin.ext
      rw [Nat.mod_eq_of_lt (by rw [hM_eq]; exact Nat.mul_lt_mul_of_pos_right a1.isLt hg_pos),
          Nat.mod_eq_of_lt (by rw [hM_eq]; exact Nat.mul_lt_mul_of_pos_right a2.isLt hg_pos)] at hy_eq
      exact Nat.eq_of_mul_eq_mul_right hg_pos hy_eq
    subst ha_eq
    have hw_eq : w1 = w2 := Subtype.ext (G.add_left_cancel heq)
    subst hw_eq; rfl
  let Pperp : AltPairing Hperp M :=
    { hM := P.hM
      e := fun u v => P.e u.val v.val
      lt_M := fun u v => P.lt_M u.val v.val
      alt := fun u => P.alt u.val
      add_left := fun u1 u2 v => P.add_left u1.val u2.val v.val
      add_right := fun u v1 v2 => P.add_right u.val v1.val v2.val
      nondeg := fun u hu => by
        rcases P.nondeg u.val (fun h => hu (Subtype.ext h)) with ⟨z, hz⟩
        rcases hdecomp z with ⟨a, b, w, hzw⟩
        refine ⟨w, ?_⟩
        rw [← hzw, P.add_right, P.add_right, P.nsmul_right, P.nsmul_right] at hz
        have hux : P.e u.val x = 0 :=
          mod_add_eq_zero_of_left_zero (P.lt_M u.val x) u.property.1 (P.skew x u.val)
        have huy : P.e u.val y0 = 0 :=
          mod_add_eq_zero_of_left_zero (P.lt_M u.val y0) u.property.2 (P.skew y0 u.val)
        rw [hux, huy] at hz
        simp only [Nat.mul_zero, Nat.zero_mod, Nat.zero_add] at hz
        rwa [Nat.mod_eq_of_lt (P.lt_M u.val w.val)] at hz }
  let lfin := List.finRange m
  let lpair := lfin.flatMap (fun a => lfin.map (fun b => (a, b)))
  let lprod := lpair.flatMap (fun p => Hperp.elems.map (fun w => (p, w)))
  let f := fun (t : (Fin m × Fin m) × { u : α // S u }) =>
    G.add (G.add (G.nsmul t.1.1.val x) (G.nsmul t.1.2.val y0)) t.2.val
  have hnd_pair : lpair.Nodup := nodup_product lfin lfin (List.nodup_finRange m) (List.nodup_finRange m)
  have hnd_prod : lprod.Nodup := nodup_product lpair Hperp.elems hnd_pair Hperp.nodup
  have hbij : lprod.length = G.elems.length :=
    nodup_bij_length lprod G.elems f hnd_prod G.nodup
      (fun t1 t2 _ _ h => hinj t1 t2 h)
      (fun t _ => G.mem_all (f t))
      (fun z _ => by
        rcases hdecomp z with ⟨a, b, w, hzw⟩
        exact ⟨((a, b), w), mem_product.mpr
          ⟨mem_product.mpr ⟨List.mem_finRange a, List.mem_finRange b⟩, Hperp.mem_all w⟩, hzw⟩)
  have hlen : lprod.length = m * m * Hperp.card := by
    rw [length_product, length_product, List.length_finRange]; rfl
  exact ⟨y0, Hperp, Pperp, by change G.elems.length = m * m * Hperp.card; omega, rfl, fun _ _ => rfl⟩

/-! ## 5. Prime Arithmetic & Square-Order Theorems -/

private theorem min_prime_divisor_exists {n : Nat} (hn : 2 ≤ n) :
    ∃ p : Nat, (2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬ (d ∣ p)) ∧ p ∣ n := by
  have find : ∀ m : Nat, (∃ d, 2 ≤ d ∧ d ≤ m ∧ d ∣ n) →
      ∃ p, (2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬ (d ∣ p)) ∧ p ∣ n := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro ⟨d, hd2, hdm, hdn⟩
      by_cases hpr : ∀ q, 2 ≤ q → q < d → ¬ (q ∣ d)
      · exact ⟨d, ⟨hd2, hpr⟩, hdn⟩
      · rcases Classical.not_forall.mp hpr with ⟨q, hq⟩
        rcases Classical.not_imp.mp hq with ⟨hq2, hq'⟩
        rcases Classical.not_imp.mp hq' with ⟨hqd, hqdv⟩
        exact ih q (by omega) ⟨q, hq2, Nat.le_refl q, Nat.dvd_trans (Classical.not_not.mp hqdv) hdn⟩
  exact find n ⟨n, hn, Nat.le_refl n, Nat.dvd_refl n⟩

private theorem prime_dvd_pow_only {p d : Nat}
    (hp : 2 ≤ p ∧ ∀ q, 2 ≤ q → q < p → ¬ (q ∣ p)) :
    ∀ k : Nat, d ∣ p ^ k → ∃ i : Nat, i ≤ k ∧ d = p ^ i
  | 0, hd => ⟨0, Nat.le_refl 0, Nat.eq_one_of_dvd_one (by simpa using hd)⟩
  | k + 1, hd => by
    by_cases hpd : p ∣ d
    · rcases hpd with ⟨d', rfl⟩
      rw [Nat.pow_succ, Nat.mul_comm (p ^ k) p] at hd
      have hd' : d' ∣ p ^ k := (Nat.mul_dvd_mul_iff_left (by omega : 0 < p)).mp hd
      rcases prime_dvd_pow_only hp k hd' with ⟨i, hi, rfl⟩
      exact ⟨i + 1, Nat.succ_le_succ hi, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    · have hcop : Nat.gcd d p = 1 := by
        have hdvd : Nat.gcd d p ∣ p := Nat.gcd_dvd_right d p
        by_cases h1g : Nat.gcd d p = 1
        · exact h1g
        · have hg2 : 2 ≤ Nat.gcd d p := by
            have := Nat.pos_of_dvd_of_pos hdvd (by omega); omega
          have hle : Nat.gcd d p ≤ p := Nat.le_of_dvd (by omega) hdvd
          by_cases heq : Nat.gcd d p = p
          · exfalso; exact hpd (heq ▸ Nat.gcd_dvd_left d p)
          · exact absurd hdvd (hp.2 _ hg2 (by omega))
      have hd_pk : d ∣ p ^ k := by
        rcases bezout_nat d p with ⟨x, y, hxy⟩
        rw [hcop] at hxy
        rcases hd with ⟨q, hq⟩
        have hpk_eq : (p ^ k : Int) = (d : Int) * (x * (p ^ k : Int) + y * (q : Int)) := by
          have h1 : (p ^ k : Int) = (x * (d : Int) + y * (p : Int)) * (p ^ k : Int) := by
            rw [hxy]; simp
          have h2 : (p : Int) * (p ^ k : Int) = (d : Int) * (q : Int) := by
            have : p * p ^ k = d * q := by rw [← hq, Nat.pow_succ, Nat.mul_comm]
            exact_mod_cast this
          rw [h1]; grind
        have hpk_pos : 0 < p ^ k := Nat.pow_pos (by omega)
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos ⟨q, hq⟩ (by
          rw [Nat.pow_succ]; exact Nat.mul_pos hpk_pos (by omega))
        let t : Int := x * (p ^ k : Int) + y * (q : Int)
        have hpk_t : (p ^ k : Int) = (d : Int) * t := hpk_eq
        have ht0 : 0 ≤ t := by
          by_cases hneg : t < 0
          · have hpos : (d : Int) * (-t) > 0 := Int.mul_pos (by omega) (by omega)
            have hneg_eq : (d : Int) * t = -((d : Int) * (-t)) := by grind
            have hpk_int_pos : (0 : Int) < (p ^ k : Int) := by exact_mod_cast hpk_pos
            rw [hpk_t, hneg_eq] at hpk_int_pos
            omega
          · omega
        refine ⟨t.toNat, ?_⟩
        have ht' : (t.toNat : Int) = t := Int.toNat_of_nonneg ht0
        have : (p ^ k : Int) = (d * t.toNat : Nat) := by push_cast; rw [ht']; exact hpk_t
        exact_mod_cast this
      rcases prime_dvd_pow_only hp k hd_pk with ⟨i, hi, heq⟩
      exact ⟨i, Nat.le_trans hi (Nat.le_succ k), heq⟩

private theorem extract_p_part {p : Nat} (hp : 2 ≤ p ∧ ∀ q, 2 ≤ q → q < p → ¬ (q ∣ p)) :
    ∀ M : Nat, 0 < M → ∃ a r : Nat, M = p ^ a * r ∧ ¬ (p ∣ r) ∧ 0 < r := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro hM
    by_cases hdiv : p ∣ M
    · rcases hdiv with ⟨M', rfl⟩
      have hM'_pos : 0 < M' := by
        by_cases h0 : M' = 0
        · rw [h0, Nat.mul_zero] at hM; omega
        · omega
      have hlt : M' < p * M' := by simpa using Nat.mul_lt_mul_of_pos_right (show 1 < p by omega) hM'_pos
      rcases ih M' hlt hM'_pos with ⟨a, r, hEq, hnd, hr⟩
      exact ⟨a + 1, r, by rw [Nat.pow_succ, hEq]; grind, hnd, hr⟩
    · exact ⟨0, M, by simp, hdiv, hM⟩

private theorem gcd_ppow_eq_one {p a r : Nat}
    (hp : 2 ≤ p ∧ ∀ q, 2 ≤ q → q < p → ¬ (q ∣ p)) (hnd : ¬ (p ∣ r)) :
    Nat.gcd (p ^ a) r = 1 := by
  rcases prime_dvd_pow_only hp a (Nat.gcd_dvd_left (p ^ a) r) with ⟨i, _, hi⟩
  cases i with
  | zero => simpa using hi
  | succ k =>
    exfalso
    have hpd : p ∣ Nat.gcd (p ^ a) r := by rw [hi, Nat.pow_succ]; exact ⟨p ^ k, by grind⟩
    exact hnd (Nat.dvd_trans hpd (Nat.gcd_dvd_right (p ^ a) r))

private theorem exists_min_exp {α : Type} (G : FinAbGroup α) (p : Nat) :
    ∀ k : Nat, (∀ z, G.nsmul (p ^ k) z = G.zero) →
    (∃ z, z ≠ G.zero) →
    ∃ j : Nat, 1 ≤ j ∧ j ≤ k ∧ (∀ z, G.nsmul (p ^ j) z = G.zero) ∧
      (∃ x, G.nsmul (p ^ (j - 1)) x ≠ G.zero) := by
  intro k
  induction k with
  | zero =>
    intro h0 ⟨z, hz⟩
    have := h0 z; simp [FinAbGroup.nsmul, G.add_zero] at this; exact absurd this hz
  | succ m ih =>
    intro hm ⟨z, hz⟩
    by_cases hprev : ∀ w, G.nsmul (p ^ m) w = G.zero
    · rcases ih hprev ⟨z, hz⟩ with ⟨j, hj1, hjm, hjk, hx⟩
      exact ⟨j, hj1, Nat.le_trans hjm (Nat.le_succ m), hjk, hx⟩
    · rcases Classical.not_forall.mp hprev with ⟨x, hx⟩
      exact ⟨m + 1, by omega, Nat.le_refl _, hm, by simpa using ⟨x, hx⟩⟩

/-- **Theorem 2 (Cassels–Tate Square-Order Theorem for Finite Abelian `p`-Groups):** -/
theorem alt_pairing_pexp_card_is_square {M p : Nat}
    (hp : 2 ≤ p ∧ ∀ q, 2 ≤ q → q < p → ¬ (q ∣ p)) :
    ∀ (n : Nat) {α : Type} [DecidableEq α] (G : FinAbGroup α) (_ : AltPairing G M)
      (k : Nat), G.card ≤ n → (∀ z, G.nsmul (p ^ k) z = G.zero) →
      ∃ s : Nat, G.card = s * s := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro α _ G P k hcard hexp
    by_cases htriv : ∀ z : α, z = G.zero
    · have hlen1 : G.card = 1 := by
        have hbij := nodup_bij_length G.elems [G.zero] (fun _ => G.zero) G.nodup (by simp)
          (fun a b _ _ _ => by rw [htriv a, htriv b])
          (fun _ _ => by simp)
          (fun b hb => ⟨G.zero, G.mem_all G.zero, (List.mem_singleton.mp hb).symm⟩)
        simpa [FinAbGroup.card] using hbij
      exact ⟨1, by omega⟩
    · rcases Classical.not_forall.mp htriv with ⟨z0, hz0⟩
      rcases exists_min_exp G p k hexp ⟨z0, hz0⟩ with ⟨j, hj1, _, hjkill, ⟨x, hxne⟩⟩
      have hm_gt1 : 1 < p ^ j := by
        have h1 : p ^ 1 ≤ p ^ j := Nat.pow_le_pow_right (by omega) hj1
        rw [Nat.pow_one] at h1; omega
      have hpm_pos : 0 < p ^ j := by omega
      have hx_min : ∀ d, 0 < d → G.nsmul d x = G.zero → p ^ j ∣ d := by
        intro d _ hdx
        rcases bezout_comb_mod_eq (a := d) (b := p ^ j) hpm_pos with ⟨ru, rv, hmod_eq⟩
        have hgx : G.nsmul (Nat.gcd d (p ^ j)) x = G.zero := by
          have hsum : G.nsmul (ru * d + rv * p ^ j) x = G.zero := by
            rw [G.nsmul_add_nat, G.nsmul_mul, hdx, G.nsmul_zero, G.zero_add,
                G.nsmul_mul, hjkill x, G.nsmul_zero]
          rw [G.nsmul_mod_eq (p ^ j) _ x (hjkill x), hmod_eq,
              ← G.nsmul_mod_eq (p ^ j) _ x (hjkill x)] at hsum
          exact hsum
        rcases prime_dvd_pow_only hp j (Nat.gcd_dvd_right d (p ^ j)) with ⟨i, hi, hgi⟩
        by_cases hij : i = j
        · rw [hij] at hgi; exact hgi ▸ Nat.gcd_dvd_left d (p ^ j)
        · exfalso
          have hpow : p ^ (j - 1) = p ^ (j - 1 - i) * p ^ i := by
            rw [← Nat.pow_add]; congr 1; omega
          exact hxne (by rw [hpow, G.nsmul_mul, ← hgi, hgx, G.nsmul_zero])
      rcases hyperbolic_split_step P x (p ^ j) hm_gt1 (hjkill x) hx_min hjkill with
        ⟨y0, Hperp, Pperp, hcard_eq, hHzero, hHadd⟩
      have hposH : 0 < Hperp.card := Hperp.card_pos
      have hlt : Hperp.card < n := by
        have hsq : 4 * Hperp.card ≤ p ^ j * p ^ j * Hperp.card :=
          Nat.mul_le_mul_right Hperp.card (Nat.mul_le_mul hm_gt1 hm_gt1)
        omega
      have hHexp : ∀ w : { z : α // P.e x z = 0 ∧ P.e y0 z = 0 }, Hperp.nsmul (p ^ j) w = Hperp.zero := by
        intro w
        apply Subtype.ext
        have hval : ∀ c : Nat, (Hperp.nsmul c w).val = G.nsmul c w.val := by
          intro c; induction c with
          | zero => exact hHzero
          | succ c' ihc =>
            calc (Hperp.nsmul (c' + 1) w).val
                = (Hperp.add w (Hperp.nsmul c' w)).val := rfl
              _ = G.add w.val (Hperp.nsmul c' w).val := hHadd w _
              _ = G.add w.val (G.nsmul c' w.val) := by rw [ihc]
              _ = G.nsmul (c' + 1) w.val := rfl
        rw [hval (p ^ j), hHzero]
        exact hjkill w.val
      rcases ih Hperp.card hlt Hperp Pperp j (Nat.le_refl _) hHexp with ⟨t, ht⟩
      exact ⟨p ^ j * t, by rw [hcard_eq, ht]; grind⟩

/-- **Theorem 3 (Unconditional Cassels–Tate Square-Order Theorem — ALL Finite Abelian Groups):** -/
theorem alt_pairing_card_is_square :
    ∀ (M : Nat) {α : Type} [DecidableEq α] (G : FinAbGroup α) (_ : AltPairing G M),
    ∃ s : Nat, G.card = s * s := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro α _ G P
    by_cases hM1 : M ≤ 1
    · have htriv : ∀ z : α, z = G.zero := by
        intro z
        by_cases hz : z = G.zero
        · exact hz
        · rcases P.nondeg z hz with ⟨y, hy⟩; have := P.lt_M z y; omega
      have hlen1 : G.card = 1 := by
        have hbij := nodup_bij_length G.elems [G.zero] (fun _ => G.zero) G.nodup (by simp)
          (fun a b _ _ _ => by rw [htriv a, htriv b])
          (fun _ _ => by simp)
          (fun b hb => ⟨G.zero, G.mem_all G.zero, (List.mem_singleton.mp hb).symm⟩)
        simpa [FinAbGroup.card] using hbij
      exact ⟨1, by omega⟩
    · rcases min_prime_divisor_exists (show 2 ≤ M by omega) with ⟨p, hp, hpdM⟩
      rcases extract_p_part hp M P.hM with ⟨a, r, hM_eq, hnd_r, hr_pos⟩
      have ha_pos : 0 < a := by
        by_cases h0 : a = 0
        · rw [h0, Nat.pow_zero, Nat.one_mul] at hM_eq; exact absurd (hM_eq ▸ hpdM) hnd_r
        · omega
      have hpa_gt1 : 1 < p ^ a := by
        have := Nat.pow_le_pow_right (show 1 ≤ p by omega) ha_pos; rw [Nat.pow_one] at this; omega
      have hpa_pos : 0 < p ^ a := by omega
      have hr_lt_M : r < M := by
        rw [hM_eq]; simpa using Nat.mul_lt_mul_of_pos_right hpa_gt1 hr_pos
      have hcop := gcd_ppow_eq_one (a := a) hp hnd_r
      rcases bezout_comb_mod_eq (a := p ^ a) (b := r) P.hM with ⟨ru, rv, hbez⟩
      rw [hcop, Nat.mod_eq_of_lt (show 1 < M by omega)] at hbez
      let Sp : α → Prop := fun z => G.nsmul (p ^ a) z = G.zero
      let Sr : α → Prop := fun z => G.nsmul r z = G.zero
      let Gp := mkSubgroup G Sp (G.nsmul_zero _) (fun x y hx hy => by
        dsimp only [Sp] at *; rw [G.nsmul_add, hx, hy, G.zero_add]) (fun x hx => by
        dsimp only [Sp] at *; rw [G.nsmul_neg, hx, G.neg_zero])
      let Gr := mkSubgroup G Sr (G.nsmul_zero _) (fun x y hx hy => by
        dsimp only [Sr] at *; rw [G.nsmul_add, hx, hy, G.zero_add]) (fun x hx => by
        dsimp only [Sr] at *; rw [G.nsmul_neg, hx, G.neg_zero])
      have horth : ∀ x y : α, Sp x → Sr y → P.e x y = 0 := by
        intro x y hx hy
        have h1 : (p ^ a * P.e x y) % M = 0 := by
          have := P.nsmul_left (p ^ a) x y; rw [hx, P.zero_left] at this; exact this.symm
        have h2 : (r * P.e x y) % M = 0 := by
          have := P.nsmul_right r x y; rw [hy, P.zero_right] at this; exact this.symm
        rcases Nat.dvd_of_mod_eq_zero h1 with ⟨q1, hq1⟩
        rcases Nat.dvd_of_mod_eq_zero h2 with ⟨q2, hq2⟩
        have hcomb : ((ru * p ^ a + rv * r) * P.e x y) % M = 0 :=
          Nat.mod_eq_zero_of_dvd ⟨ru * q1 + rv * q2, by
            calc (ru * p ^ a + rv * r) * P.e x y
                = ru * (p ^ a * P.e x y) + rv * (r * P.e x y) := by grind
              _ = ru * (M * q1) + rv * (M * q2) := by rw [hq1, hq2]
              _ = M * (ru * q1 + rv * q2) := by grind⟩
        have hmul_mod : (((ru * p ^ a + rv * r) % M) * P.e x y) % M =
                        ((ru * p ^ a + rv * r) * P.e x y) % M := by simp [Nat.mul_mod]
        rw [← hmul_mod, hbez, Nat.one_mul, Nat.mod_eq_of_lt (P.lt_M x y)] at hcomb
        exact hcomb
      have horth_rev : ∀ x y : α, Sr x → Sp y → P.e x y = 0 := fun x y hx hy =>
        mod_add_eq_zero_of_left_zero (P.lt_M x y) (horth y x hy hx) (P.skew y x)
      have hdecomp : ∀ z : α, ∃ (xp : { u // Sp u }) (xr : { u // Sr u }),
          G.add xp.val xr.val = z := by
        intro z
        have h1 : Sp (G.nsmul (rv * r) z) := by
          dsimp only [Sp]; rw [← G.nsmul_mul]
          have : p ^ a * (rv * r) = rv * M := by rw [hM_eq]; grind
          rw [this, G.nsmul_mul, AltPairing.M_nsmul_eq_zero P z, G.nsmul_zero]
        have h2 : Sr (G.nsmul (ru * p ^ a) z) := by
          dsimp only [Sr]; rw [← G.nsmul_mul]
          have : r * (ru * p ^ a) = ru * M := by rw [hM_eq]; grind
          rw [this, G.nsmul_mul, AltPairing.M_nsmul_eq_zero P z, G.nsmul_zero]
        refine ⟨⟨G.nsmul (rv * r) z, h1⟩, ⟨G.nsmul (ru * p ^ a) z, h2⟩, ?_⟩
        rw [← G.nsmul_add_nat, Nat.add_comm, G.nsmul_mod_eq M _ z (AltPairing.M_nsmul_eq_zero P z), hbez]
        simp [FinAbGroup.nsmul, G.add_zero]
      have hinter : ∀ z : α, Sp z → Sr z → z = G.zero := fun z h1 h2 => by
        have hz : G.nsmul (ru * p ^ a + rv * r) z = G.zero := by
          rw [G.nsmul_add_nat, G.nsmul_mul, h1, G.nsmul_zero, G.zero_add,
              G.nsmul_mul, h2, G.nsmul_zero]
        rw [G.nsmul_mod_eq M _ z (AltPairing.M_nsmul_eq_zero P z), hbez] at hz
        simpa [FinAbGroup.nsmul, G.add_zero] using hz
      have hinj : ∀ (t1 t2 : { u // Sp u } × { u // Sr u }),
          G.add t1.1.val t1.2.val = G.add t2.1.val t2.2.val → t1 = t2 := by
        rintro ⟨xp1, xr1⟩ ⟨xp2, xr2⟩ heq
        let d := G.add xp1.val (G.neg xp2.val)
        have hdp : Sp d := (Gp.add xp1 (Gp.neg xp2)).property
        have hd_eq : d = G.add xr2.val (G.neg xr1.val) := by
          apply G.add_left_cancel (x := xp2.val)
          apply G.add_left_cancel (x := xr1.val)
          calc G.add xr1.val (G.add xp2.val d)
              = G.add xr1.val (G.add (G.add xp2.val (G.neg xp2.val)) xp1.val) := by
                  dsimp only [d]; congr 1
                  rw [G.add_comm xp1.val (G.neg xp2.val), ← G.add_assoc]
            _ = G.add xr1.val xp1.val := by rw [G.add_neg, G.zero_add]
            _ = G.add xp1.val xr1.val := G.add_comm _ _
            _ = G.add xp2.val xr2.val := heq
            _ = G.add xp2.val (G.add (G.add xr1.val (G.neg xr1.val)) xr2.val) := by
                  rw [G.add_neg, G.zero_add]
            _ = G.add xp2.val (G.add xr1.val (G.add xr2.val (G.neg xr1.val))) := by
                  congr 1; rw [G.add_assoc, G.add_comm (G.neg xr1.val) xr2.val]
            _ = G.add xr1.val (G.add xp2.val (G.add xr2.val (G.neg xr1.val))) := by
                  rw [← G.add_assoc, G.add_comm xp2.val xr1.val, G.add_assoc]
        have hdr : Sr d := hd_eq ▸ (Gr.add xr2 (Gr.neg xr1)).property
        have hd0 : d = G.zero := hinter d hdp hdr
        have hxp : xp1 = xp2 := Subtype.ext (by
          apply G.add_left_cancel (x := G.neg xp2.val)
          rw [G.neg_add, G.add_comm (G.neg xp2.val) xp1.val]; exact hd0)
        subst hxp
        have hxr : xr1 = xr2 := Subtype.ext (G.add_left_cancel heq)
        subst hxr; rfl
      let lprod := Gp.elems.flatMap (fun xp => Gr.elems.map (fun xr => (xp, xr)))
      have hcard_prod : G.card = Gp.card * Gr.card := by
        have hbij := nodup_bij_length lprod G.elems (fun t => G.add t.1.val t.2.val)
          (nodup_product Gp.elems Gr.elems Gp.nodup Gr.nodup) G.nodup
          (fun t1 t2 _ _ h => hinj t1 t2 h)
          (fun t _ => G.mem_all _)
          (fun z _ => by
            rcases hdecomp z with ⟨xp, xr, hz⟩
            exact ⟨(xp, xr), mem_product.mpr ⟨Gp.mem_all xp, Gr.mem_all xr⟩, hz⟩)
        rw [length_product] at hbij; exact hbij.symm
      let Pp : AltPairing Gp M :=
        { hM := P.hM
          e := fun u v => P.e u.val v.val
          lt_M := fun u v => P.lt_M u.val v.val
          alt := fun u => P.alt u.val
          add_left := fun u1 u2 v => P.add_left u1.val u2.val v.val
          add_right := fun u v1 v2 => P.add_right u.val v1.val v2.val
          nondeg := fun u hu => by
            rcases P.nondeg u.val (fun h => hu (Subtype.ext h)) with ⟨z, hz⟩
            rcases hdecomp z with ⟨xp, xr, hz_eq⟩
            refine ⟨xp, ?_⟩
            rw [← hz_eq, P.add_right, horth u.val xr.val u.property xr.property, Nat.add_zero] at hz
            rwa [Nat.mod_eq_of_lt (P.lt_M u.val xp.val)] at hz }
      have hpa_dvd_er : ∀ u v : { z // Sr z }, p ^ a ∣ P.e u.val v.val := fun u v => by
        have h0 : (r * P.e u.val v.val) % M = 0 := by
          have := P.nsmul_left r u.val v.val; rw [u.property, P.zero_left] at this; exact this.symm
        rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q, hq⟩
        have hmul : r * P.e u.val v.val = r * (p ^ a * q) := by
          calc r * P.e u.val v.val = M * q := hq
            _ = (p ^ a * r) * q := by rw [hM_eq]
            _ = r * (p ^ a * q) := by grind
        exact ⟨q, Nat.eq_of_mul_eq_mul_left hr_pos hmul⟩
      let Pr : AltPairing Gr r :=
        { hM := hr_pos
          e := fun u v => P.e u.val v.val / p ^ a
          lt_M := fun u v => by
            have hlt : P.e u.val v.val < p ^ a * r := by
              calc P.e u.val v.val < M := P.lt_M u.val v.val
                _ = p ^ a * r := hM_eq
            exact Nat.div_lt_of_lt_mul hlt
          alt := fun u => by simp [P.alt u.val]
          add_left := fun u1 u2 v => by
            rcases hpa_dvd_er u1 v with ⟨q1, hq1⟩
            rcases hpa_dvd_er u2 v with ⟨q2, hq2⟩
            rcases hpa_dvd_er (Gr.add u1 u2) v with ⟨q3, hq3⟩
            have hadd : P.e (Gr.add u1 u2).val v.val = (P.e u1.val v.val + P.e u2.val v.val) % M :=
              P.add_left u1.val u2.val v.val
            rw [hq3, hq1, hq2, hM_eq, show p ^ a * q1 + p ^ a * q2 = p ^ a * (q1 + q2) by grind,
                Nat.mul_mod_mul_left] at hadd
            have hq3_eq : q3 = (q1 + q2) % r := Nat.eq_of_mul_eq_mul_left hpa_pos hadd
            show P.e (Gr.add u1 u2).val v.val / p ^ a =
                 (P.e u1.val v.val / p ^ a + P.e u2.val v.val / p ^ a) % r
            rw [hq3, hq1, hq2, Nat.mul_div_cancel_left _ hpa_pos,
                Nat.mul_div_cancel_left _ hpa_pos, Nat.mul_div_cancel_left _ hpa_pos, hq3_eq]
          add_right := fun u v1 v2 => by
            rcases hpa_dvd_er u v1 with ⟨q1, hq1⟩
            rcases hpa_dvd_er u v2 with ⟨q2, hq2⟩
            rcases hpa_dvd_er u (Gr.add v1 v2) with ⟨q3, hq3⟩
            have hadd : P.e u.val (Gr.add v1 v2).val = (P.e u.val v1.val + P.e u.val v2.val) % M :=
              P.add_right u.val v1.val v2.val
            rw [hq3, hq1, hq2, hM_eq, show p ^ a * q1 + p ^ a * q2 = p ^ a * (q1 + q2) by grind,
                Nat.mul_mod_mul_left] at hadd
            have hq3_eq : q3 = (q1 + q2) % r := Nat.eq_of_mul_eq_mul_left hpa_pos hadd
            show P.e u.val (Gr.add v1 v2).val / p ^ a =
                 (P.e u.val v1.val / p ^ a + P.e u.val v2.val / p ^ a) % r
            rw [hq3, hq1, hq2, Nat.mul_div_cancel_left _ hpa_pos,
                Nat.mul_div_cancel_left _ hpa_pos, Nat.mul_div_cancel_left _ hpa_pos, hq3_eq]
          nondeg := fun u hu => by
            rcases P.nondeg u.val (fun h => hu (Subtype.ext h)) with ⟨z, hz⟩
            rcases hdecomp z with ⟨xp, xr, hz_eq⟩
            refine ⟨xr, ?_⟩
            rw [← hz_eq, P.add_right, horth_rev u.val xp.val u.property xp.property, Nat.zero_add] at hz
            rw [Nat.mod_eq_of_lt (P.lt_M u.val xr.val)] at hz
            rcases hpa_dvd_er u xr with ⟨q, hq⟩
            rw [hq, Nat.mul_div_cancel_left _ hpa_pos]
            intro hq0; rw [hq0, Nat.mul_zero] at hq; exact hz hq }
      have hGp_exp : ∀ u : { z // Sp z }, Gp.nsmul (p ^ a) u = Gp.zero := fun u =>
        Subtype.ext (by rw [mkSubgroup_nsmul_val]; exact u.property)
      rcases alt_pairing_pexp_card_is_square hp Gp.card Gp Pp a (Nat.le_refl _) hGp_exp with ⟨s1, hs1⟩
      rcases ih r hr_lt_M Gr Pr with ⟨s2, hs2⟩
      exact ⟨s1 * s2, by rw [hcard_prod, hs1, hs2]; grind⟩

/-! ## 6. Direct Bridge to Strong BSD Parity Pinch & Concrete `(ℤ/2ℤ)²` Witness -/

/-- **Theorem 4 (Strong BSD Parity Pinch Directly From a Cassels–Tate Alternating Pairing):** -/
theorem strongBSD_parity_pinch_from_cassels_pairing
    {α : Type} [DecidableEq α] (Sha : FinAbGroup α) {M : Nat} (P : AltPairing Sha M)
    (p num den vn vd : Nat)
    (hp : 2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬ (d ∣ p))
    (hbsd : Sha.card * num = den)
    (hvn : hasExactPadicVal p num vn) (hvd : hasExactPadicVal p den vd)
    (hs_val : ∀ s, Sha.card = s * s → ∃ k, hasExactPadicVal p s k) :
    ∃ k : Nat, vd = vn + 2 * k := by
  rcases alt_pairing_card_is_square M Sha P with ⟨s, hs⟩
  rcases hs_val s hs with ⟨k, hk⟩
  rw [hs] at hbsd
  have hprod := exactVal_mul hp (exactVal_mul hp hk hk) hvn
  rw [hbsd] at hprod
  have heq := hasExactPadicVal_unique hvd hprod
  exact ⟨k, by omega⟩

/-- Concrete Klein-4 group `(ℤ/2ℤ)²` modeling `#Sha = 4` (e.g. `226005g3`, `194040co6`). -/
def klein4 : FinAbGroup (Bool × Bool) where
  elems := [(false, false), (false, true), (true, false), (true, true)]
  nodup := by decide
  mem_all := by rintro ⟨a, b⟩; cases a <;> cases b <;> decide
  zero := (false, false)
  add x y := (xor x.1 y.1, xor x.2 y.2)
  neg x := x
  add_assoc := by rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
  add_comm := by rintro ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> decide
  zero_add := by rintro ⟨a, b⟩; cases a <;> cases b <;> decide
  add_neg := by rintro ⟨a, b⟩; cases a <;> cases b <;> decide

/-- Canonical non-degenerate symplectic alternating pairing `(ℤ/2ℤ)² × (ℤ/2ℤ)² → ℤ/2ℤ`. -/
def klein4CasselsPairing : AltPairing klein4 2 where
  hM := by decide
  e x y := if xor (x.1 && y.2) (x.2 && y.1) then 1 else 0
  lt_M := by rintro ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> decide
  alt := by rintro ⟨a, b⟩; cases a <;> cases b <;> decide
  add_left := by rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
  add_right := by rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
  nondeg := by
    rintro ⟨a, b⟩ hne
    cases a <;> cases b
    · exact absurd rfl hne
    · exact ⟨(true, false), by decide⟩
    · exact ⟨(false, true), by decide⟩
    · exact ⟨(false, true), by decide⟩

/-- **Theorem 5 (Kernel-Verified Klein-4 `Sha` Symplectic Witness, 0 Axioms!):** -/
theorem sha4_klein_alt_pairing_verified :
    klein4.card = 2 * 2 ∧
    klein4CasselsPairing.e (true, false) (false, true) = 1 ∧
    klein4CasselsPairing.e (true, true) (true, true) = 0 := by
  decide

#print axioms hyperbolic_split_step
#print axioms alt_pairing_pexp_card_is_square
#print axioms alt_pairing_card_is_square
#print axioms strongBSD_parity_pinch_from_cassels_pairing
#print axioms sha4_klein_alt_pairing_verified
#print axioms FinAbGroup.add_zero
#print axioms FinAbGroup.neg_add
#print axioms FinAbGroup.add_left_cancel
#print axioms FinAbGroup.neg_zero
#print axioms FinAbGroup.nsmul_zero
#print axioms FinAbGroup.nsmul_add
#print axioms FinAbGroup.nsmul_add_nat
#print axioms FinAbGroup.nsmul_mul
#print axioms FinAbGroup.neg_add_dist
#print axioms FinAbGroup.nsmul_neg
#print axioms FinAbGroup.nsmul_mod_eq
#print axioms FinAbGroup.card_pos
#print axioms AltPairing.zero_left
#print axioms AltPairing.zero_right
#print axioms AltPairing.skew
#print axioms AltPairing.nsmul_left
#print axioms AltPairing.nsmul_right
#print axioms AltPairing.neg_left
#print axioms AltPairing.neg_left_eq_right
#print axioms AltPairing.neg_right_eq_left
#print axioms AltPairing.M_nsmul_eq_zero

end BSDCertCasselsTateWave60
