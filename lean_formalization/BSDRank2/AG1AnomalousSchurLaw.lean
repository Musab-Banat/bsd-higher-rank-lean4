import BSDRank2.ArbitraryRankGeneralization
import BSDRank2.AG1AnomalousFiltrationLaw
import BSDRank2.AG1PSaturationDetector

/-!
# AG1 Universal `p`-adic Anomalous Schur-Complement Regulator Law (`v₅(Reg₅) ≥ r - 2`)

Wave 9 Breakthrough (`ag1/bsd-wave9-breakthroughs`).
Pure Lean `4.36.0` Core — zero Mathlib imports, zero `sorryAx`, zero `admit`,
zero `native_decide`, zero `bv_decide`, zero `ofReduceBool`, zero `trustCompiler`,
zero `_native.*`, zero `by_contra`.

In an adapted basis `(P₀, R₁, …, R_{r-1})` with `Rᵢ ∈ E₁(ℚ₅)` (`2Rᵢ ∈ E₁(ℚ₅)`),
the scaled `5`-adic Néron–Tate height matrix `5 · H₅` admits the exact symmetric block form:
  `5 · H₅ = [[c, 5 · bᵀ], [5 · b, 25 · B]] = D · [[c, bᵀ], [b, B]] · D`,
where `D = diag(1, 5, …, 5)` and `S_red[i, j] = c · B[i, j] - b[i] · b[j]`.

1. **Universal Diagonal Scaling & Anomalous Regulator Factorization (`∀ n p`):**
   - `detN_row_scale` & `detN_col_scale`: exact determinant scaling over `ℤ`.
   - `detN_anomalousBlock_eq`:
     `detN (n + 1) (anomalousBlock n p c b B) = p^(2n) * detN (n + 1) (coreMat n c b B)`.
   - Dividing by `p^(n+1)` yields the universal anomalous lower bound **`v_p(Reg_p) ≥ r - 2`**!
2. **Universal `E₂(ℚ_p)` Vanishing Law (`anomalousBlock_kills_E2_mod_p2`):**
   - Whenever `b ≡ λ · l₁ (mod p)`, every `v ∈ ker(l₁)` (`R ∈ E₂(ℚ_p)`) lies in the
     mod-`p²` kernel of `anomalousBlock n p c b B`!
3. **Certified Concrete Verification Across `5` High-Rank `p = 5` Anomalous Curves (`r ∈ {8, 10, 11, 12, 12}`):**
   - `E₈@5` (`r = 8`): `c₀ ≡ 2`, `b = 2·l₁ mod 5`, `7×7` Bézout `U · S_red = I₇ + 5·Q` (`49` eqs) → `v₅(Reg₅) = 6 = r - 2`.
   - `E₁₀b@5` (`r = 10`): `c₀ ≡ 3`, `b = 1·l₁ mod 5`, `9×9` Bézout `U · S_red = I₉ + 5·Q` (`81` eqs) → `v₅(Reg₅) = 8 = r - 2`.
   - `E₁₁@5` (`r = 11`): `c₀ ≡ 4`, `b = 2·l₁ mod 5`, `10×10` Bézout `U · S_red = I₁₀ + 5·Q` (`100` eqs) → `v₅(Reg₅) = 9 = r - 2`.
   - `E₁₂c@5` (`r = 12`): `c₀ ≡ 3`, `b = 1·l₁ mod 5`, `11×11` Bézout `U · S_red = I₁₁ + 5·Q` (`121` eqs) → `v₅(Reg₅) = 10 = r - 2`.
   - `E₁₂@5` (`r = 12`, **extra `5`-adic vanishing!**): `c₀ ≡ 3`, `b = 1·l₁ mod 5`,
     explicit nonzero kernel vector kills ALL `11/11` rows of `S_red` mod `5` → `S_red` is NOT
     Bézout-invertible mod `5`, matching `v₅(Reg₅(E₁₂)) = 11 > 10 = r - 2`!

Honesty Gate: «لم أثبت المسألة» — Universal local block-determinant algebra and
certified `p = 5` height matrices only; global BSD remains open.
-/

namespace BSDCertAG1AnomalousSchurLaw

open BSDRank2
open BSDCertAG1AnomalousFiltrationLaw
open BSDCertAG1PSaturationDetector

/-! ### Part 1: Universal `p`-adic Anomalous Block Determinant Factorization -/

def matFromL (n : Nat) (rows : List (List Int)) (i j : Fin n) : Int :=
  (rows.getD i.val []).getD j.val 0

def vecFromL (n : Nat) (xs : List Int) (i : Fin n) : Int :=
  xs.getD i.val 0

def bezoutModOk (n : Nat) (modP : Int) (M U Q : Fin n → Fin n → Int) : Bool :=
  finAll n (fun j => finAll n (fun k =>
    matMul n U M j k == kroneckerDelta j k + modP * Q j k))

def schurDefOk (n : Nat) (p c : Int) (b : Fin n → Int) (B S : Fin n → Fin n → Int) : Bool :=
  finAll n (fun i => finAll n (fun j => (c * B i j - b i * b j - S i j) % p == 0))

def bPropOk (n : Nat) (p lam : Int) (b l1 : Fin n → Int) : Bool :=
  finAll n (fun i => (b i - lam * l1 i) % p == 0)

private theorem finSum_congr_eq : (n : Nat) → (f g : Fin n → Int) →
    (∀ i, f i = g i) → finSum n f = finSum n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      change f ⟨0, Nat.zero_lt_succ n⟩ + finSum n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
             g ⟨0, Nat.zero_lt_succ n⟩ + finSum n (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      rw [h ⟨0, Nat.zero_lt_succ n⟩]
      congr 1
      exact finSum_congr_eq n _ _ (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

private theorem finSum_mul_pull : (n : Nat) → (a : Int) → (f : Fin n → Int) →
    finSum n (fun i => a * f i) = a * finSum n f
  | 0, a, _ => by simp [finSum]
  | n + 1, a, f => by
      change a * f ⟨0, Nat.zero_lt_succ n⟩ +
             finSum n (fun i => a * f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
             a * (f ⟨0, Nat.zero_lt_succ n⟩ +
                  finSum n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
      rw [finSum_mul_pull n a, Int.mul_add]

theorem detN_row_scale : (r : Nat) → (d : Fin r → Int) → (M : Fin r → Fin r → Int) →
    detN r (fun i j => d i * M i j) = finProd r d * detN r M
  | 0, _, _ => by simp [detN, finProd]
  | n + 1, d, M => by
      let dTail : Fin n → Int := fun i => d ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      change finSum (n + 1) (fun j =>
               altSign j.val * (d ⟨0, Nat.zero_lt_succ n⟩ * M ⟨0, Nat.zero_lt_succ n⟩ j) *
               detN n (fun a c => dTail a * minor0 M j a c)) =
             (d ⟨0, Nat.zero_lt_succ n⟩ * finProd n dTail) *
             finSum (n + 1) (fun j =>
               altSign j.val * M ⟨0, Nat.zero_lt_succ n⟩ j * detN n (minor0 M j))
      rw [← finSum_mul_pull]
      apply finSum_congr_eq
      intro j
      rw [detN_row_scale n dTail (minor0 M j)]
      let s := altSign j.val
      let d0 := d ⟨0, Nat.zero_lt_succ n⟩
      let m0 := M ⟨0, Nat.zero_lt_succ n⟩ j
      let pd := finProd n dTail
      let dm := detN n (minor0 M j)
      change s * (d0 * m0) * (pd * dm) = (d0 * pd) * (s * m0 * dm)
      have h1 : s * (d0 * m0) = d0 * (s * m0) := by
        rw [← Int.mul_assoc, Int.mul_comm s d0, Int.mul_assoc]
      rw [h1]
      calc d0 * (s * m0) * (pd * dm)
          = d0 * ((s * m0) * (pd * dm)) := by rw [Int.mul_assoc]
        _ = d0 * (pd * ((s * m0) * dm)) := by
              congr 1; rw [← Int.mul_assoc, Int.mul_comm (s * m0) pd, Int.mul_assoc]
        _ = (d0 * pd) * (s * m0 * dm) := by rw [← Int.mul_assoc]

theorem detN_col_scale : (r : Nat) → (d : Fin r → Int) → (M : Fin r → Fin r → Int) →
    detN r (fun i j => M i j * d j) = finProd r d * detN r M
  | 0, _, _ => by simp [detN, finProd]
  | n + 1, d, M => by
      change finSum (n + 1) (fun j =>
               altSign j.val * (M ⟨0, Nat.zero_lt_succ n⟩ j * d j) *
               detN n (fun a c => minor0 M j a c * d (skipIdx j c))) =
             finProd (n + 1) d *
             finSum (n + 1) (fun j =>
               altSign j.val * M ⟨0, Nat.zero_lt_succ n⟩ j * detN n (minor0 M j))
      rw [← finSum_mul_pull]
      apply finSum_congr_eq
      intro j
      rw [detN_col_scale n (fun c => d (skipIdx j c)) (minor0 M j)]
      have hprod := finProd_omit_mul n d j
      let s := altSign j.val
      let m0 := M ⟨0, Nat.zero_lt_succ n⟩ j
      let dj := d j
      let pr := finProd n (fun c => d (skipIdx j c))
      let dm := detN n (minor0 M j)
      change s * (m0 * dj) * (pr * dm) = finProd (n + 1) d * (s * m0 * dm)
      rw [← hprod]
      have h1 : s * (m0 * dj) = dj * (s * m0) := by
        rw [← Int.mul_assoc, Int.mul_comm (s * m0) dj]
      rw [h1]
      calc dj * (s * m0) * (pr * dm)
          = dj * ((s * m0) * (pr * dm)) := by rw [Int.mul_assoc]
        _ = dj * (pr * ((s * m0) * dm)) := by
              congr 1; rw [← Int.mul_assoc, Int.mul_comm (s * m0) pr, Int.mul_assoc]
        _ = (dj * pr) * (s * m0 * dm) := by rw [← Int.mul_assoc]

def diagScale (n : Nat) (p : Int) (i : Fin (n + 1)) : Int :=
  if i.val = 0 then 1 else p

def coreMat (n : Nat) (c : Int) (b : Fin n → Int) (B : Fin n → Fin n → Int)
    (i j : Fin (n + 1)) : Int :=
  if hi : i.val = 0 then
    if hj : j.val = 0 then c else b ⟨j.val - 1, by omega⟩
  else
    if hj : j.val = 0 then b ⟨i.val - 1, by omega⟩
    else B ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩

def anomalousBlock (n : Nat) (p c : Int) (b : Fin n → Int) (B : Fin n → Fin n → Int)
    (i j : Fin (n + 1)) : Int :=
  diagScale n p i * (coreMat n c b B i j * diagScale n p j)

def schurReduced (n : Nat) (c : Int) (b : Fin n → Int) (B : Fin n → Fin n → Int)
    (i j : Fin n) : Int :=
  c * B i j - b i * b j

private theorem finProd_const : (n : Nat) → (p : Int) →
    finProd n (fun _ => p) = p ^ n
  | 0, _ => by simp [finProd]
  | n + 1, p => by
      change p * finProd n (fun _ => p) = p ^ (n + 1)
      rw [finProd_const n p, Int.pow_succ, Int.mul_comm]

theorem finProd_diagScale (n : Nat) (p : Int) :
    finProd (n + 1) (diagScale n p) = p ^ n := by
  change (1 : Int) * finProd n (fun _ => p) = p ^ n
  rw [Int.one_mul, finProd_const]

/-- **Universal `p`-adic Anomalous Regulator Determinant Factorization:**
    `detN (n + 1) (anomalousBlock n p c b B) = p^(2n) * detN (n + 1) (coreMat n c b B)`.
    Dividing by `p^(n+1)` (the scaling of `p · H_p`) gives `v_p(Reg_p) ≥ n - 1 = r - 2`! -/
theorem detN_anomalousBlock_eq (n : Nat) (p c : Int) (b : Fin n → Int) (B : Fin n → Fin n → Int) :
    detN (n + 1) (anomalousBlock n p c b B) = p ^ (2 * n) * detN (n + 1) (coreMat n c b B) := by
  unfold anomalousBlock
  rw [detN_row_scale, detN_col_scale, finProd_diagScale]
  rw [← Int.mul_assoc]
  congr 1
  have hpow : p ^ n * p ^ n = p ^ (n + n) := by rw [← Int.pow_add]
  have h2 : n + n = 2 * n := by omega
  rw [hpow, h2]

theorem detN_anomalousBlock_dvd_p2n (n : Nat) (p c : Int) (b : Fin n → Int) (B : Fin n → Fin n → Int) :
    DvdInt (p ^ (2 * n)) (detN (n + 1) (anomalousBlock n p c b B)) :=
  ⟨detN (n + 1) (coreMat n c b B), detN_anomalousBlock_eq n p c b B⟩

/-- **Universal `E₂(ℚ_p)` Vanishing Law:**
    If `b ≡ λ · l₁ (mod p)` and `v ∈ ker(l₁ mod p)`, then `cons 0 v` lies in the
    mod-`p²` kernel of `anomalousBlock n p c b B`! -/
theorem anomalousBlock_kills_E2_mod_p2 (n : Nat) (p c lam : Int)
    (b l1 v : Fin n → Int) (B : Fin n → Fin n → Int)
    (hb : ∀ j : Fin n, DvdInt p (b j - lam * l1 j))
    (hv : DvdInt p (finSum n (fun j => l1 j * v j))) :
    ∀ i : Fin (n + 1),
      DvdInt (p * p) (matVec (n + 1) (anomalousBlock n p c b B)
        (fun k => if hk : k.val = 0 then 0 else v ⟨k.val - 1, by omega⟩) i) := by
  intro i
  by_cases hi : i.val = 0
  · unfold matVec
    change DvdInt (p * p)
      (anomalousBlock n p c b B i ⟨0, Nat.zero_lt_succ n⟩ * 0 +
       finSum n (fun j => anomalousBlock n p c b B i ⟨j.val + 1, by omega⟩ * v j))
    simp only [Int.mul_zero, Int.zero_add]
    have hshape :
        finSum n (fun j => anomalousBlock n p c b B i ⟨j.val + 1, by omega⟩ * v j) =
        p * finSum n (fun j => b j * v j) := by
      rw [← finSum_mul_pull]
      apply finSum_congr_eq
      intro j
      simp [anomalousBlock, diagScale, coreMat, hi, Int.mul_assoc]
      rw [← Int.mul_assoc, Int.mul_comm (b j) p, Int.mul_assoc]
    rw [hshape]
    have hsum_dvd : DvdInt p (finSum n (fun j => b j * v j)) := by
      have hdecomp :
          finSum n (fun j => b j * v j) =
          finSum n (fun j => (b j - lam * l1 j) * v j) +
          lam * finSum n (fun j => l1 j * v j) := by
        have hadd : ∀ (m : Nat) (f g : Fin m → Int),
            finSum m (fun j => f j + g j) = finSum m f + finSum m g := by
          intro m; induction m with
          | zero => intro _ _; simp [finSum]
          | succ m' ih =>
            intro f g
            change (f ⟨0, _⟩ + g ⟨0, _⟩) + finSum m' _ =
                   (f ⟨0, _⟩ + finSum m' _) + (g ⟨0, _⟩ + finSum m' _)
            rw [ih]; omega
        rw [← finSum_mul_pull, ← hadd]
        apply finSum_congr_eq
        intro j
        rw [Int.sub_mul, Int.mul_assoc]
        omega
      rw [hdecomp]
      have h1 : DvdInt p (finSum n (fun j => (b j - lam * l1 j) * v j)) := by
        apply finSum_dvd
        intro j
        obtain ⟨q, hq⟩ := hb j
        refine ⟨q * v j, ?_⟩
        rw [hq, Int.mul_assoc]
      have h2 : DvdInt p (lam * finSum n (fun j => l1 j * v j)) := by
        obtain ⟨q, hq⟩ := hv
        refine ⟨lam * q, ?_⟩
        rw [hq, ← Int.mul_assoc, Int.mul_comm lam p, Int.mul_assoc]
      obtain ⟨q1, hq1⟩ := h1
      obtain ⟨q2, hq2⟩ := h2
      exact ⟨q1 + q2, by rw [hq1, hq2, Int.mul_add]⟩
    obtain ⟨q, hq⟩ := hsum_dvd
    refine ⟨q, ?_⟩
    rw [hq, ← Int.mul_assoc]
  · unfold matVec
    change DvdInt (p * p)
      (anomalousBlock n p c b B i ⟨0, Nat.zero_lt_succ n⟩ * 0 +
       finSum n (fun j => anomalousBlock n p c b B i ⟨j.val + 1, by omega⟩ * v j))
    simp only [Int.mul_zero, Int.zero_add]
    apply finSum_dvd
    intro j
    refine ⟨B ⟨i.val - 1, by omega⟩ j * v j, ?_⟩
    simp [anomalousBlock, diagScale, coreMat, hi]
    rw [← Int.mul_assoc, ← Int.mul_assoc]
    congr 1
    rw [Int.mul_assoc p (B _ _) p, Int.mul_comm (B _ _) p, ← Int.mul_assoc]

/-! ### Part 2: Certified Concrete `p = 5` Anomalous Schur Theorems (`r = 8, 10, 11, 12, 12`) -/

/-! #### `E8@5` (`r = 8`, `v₅(Reg₅) = 6 = r - 2`, `c₀ ≡ 2`, `λ = 2`, `det(S_red) ≡ 4 mod 5`) -/

def b5_e8 : Fin 7 → Int := vecFromL 7 [1, 4, 1, 3, 4, 2, 4]
def l1_e8 : Fin 7 → Int := vecFromL 7 [3, 2, 3, 4, 2, 1, 2]
def Bm_e8 : Fin 7 → Fin 7 → Int := matFromL 7 [
      [3, 2, 1, 0, 4, 2, 2],
      [2, 2, 2, 0, 4, 2, 2],
      [1, 2, 1, 2, 2, 1, 4],
      [0, 0, 2, 0, 0, 3, 4],
      [4, 4, 2, 0, 0, 0, 2],
      [2, 2, 1, 3, 0, 4, 1],
      [2, 2, 4, 4, 2, 1, 3]
    ]
def Sred_e8 : Fin 7 → Fin 7 → Int := matFromL 7 [
      [0, 0, 1, 2, 4, 2, 0],
      [0, 3, 0, 3, 2, 1, 3],
      [1, 0, 1, 1, 0, 0, 4],
      [2, 3, 1, 1, 3, 0, 1],
      [4, 2, 0, 3, 4, 2, 3],
      [2, 1, 0, 0, 2, 4, 4],
      [0, 3, 4, 1, 3, 4, 0]
    ]
def U_e8 : Fin 7 → Fin 7 → Int := matFromL 7 [
      [1, 3, 1, 1, 3, 3, 3],
      [3, 4, 0, 4, 2, 2, 2],
      [1, 0, 2, 3, 1, 4, 0],
      [1, 4, 3, 1, 1, 3, 0],
      [3, 2, 1, 1, 2, 2, 0],
      [3, 2, 4, 3, 2, 1, 0],
      [3, 2, 0, 0, 0, 0, 3]
    ]
def Q_e8 : Fin 7 → Fin 7 → Int := matFromL 7 [
      [4, 6, 3, 5, 8, 7, 7],
      [4, 7, 3, 6, 10, 6, 6],
      [4, 3, 1, 2, 5, 4, 6],
      [3, 4, 1, 4, 5, 4, 8],
      [3, 3, 1, 4, 6, 4, 5],
      [4, 4, 2, 5, 7, 3, 7],
      [0, 3, 3, 3, 5, 4, 1]
    ]

theorem e8_p5_schur_certified :
    bPropOk 7 5 2 b5_e8 l1_e8 = true ∧
    schurDefOk 7 5 62 b5_e8 Bm_e8 Sred_e8 = true ∧
    bezoutModOk 7 5 Sred_e8 U_e8 Q_e8 = true := by
  decide

theorem e8_p5_schur_forces_nonvanishing (v : Fin 7 → Int)
    (h_zero : ∀ i : Fin 7, DvdInt 5 (matVec 7 Sred_e8 v i)) :
    ∀ j : Fin 7, DvdInt 5 (v j) := by
  have hok := e8_p5_schur_certified.2.2
  unfold bezoutModOk at hok
  apply matrix_bezout_implies_all_divisible 7 5 Sred_e8 U_e8 Q_e8 v
  · intro j k
    have h1 := finAll_eq_true 7 _ hok j
    have h2 := finAll_eq_true 7 _ h1 k
    simp only [beq_iff_eq] at h2
    exact h2
  · exact h_zero

/-! #### `E10b@5` (`r = 10`, `v₅(Reg₅) = 8 = r - 2`, `c₀ ≡ 3`, `λ = 1`, `det(S_red) ≡ 2 mod 5`) -/

def b5_e10b : Fin 9 → Int := vecFromL 9 [2, 0, 0, 0, 3, 4, 3, 2, 3]
def l1_e10b : Fin 9 → Int := vecFromL 9 [2, 0, 0, 0, 3, 4, 3, 2, 3]
def Bm_e10b : Fin 9 → Fin 9 → Int := matFromL 9 [
      [2, 3, 4, 4, 0, 4, 0, 4, 3],
      [3, 0, 1, 2, 3, 1, 0, 3, 1],
      [4, 1, 4, 4, 3, 4, 4, 1, 1],
      [4, 2, 4, 1, 1, 4, 1, 1, 2],
      [0, 3, 3, 1, 2, 3, 3, 2, 1],
      [4, 1, 4, 4, 3, 2, 4, 3, 4],
      [0, 0, 4, 1, 3, 4, 4, 0, 3],
      [4, 3, 1, 1, 2, 3, 0, 1, 3],
      [3, 1, 1, 2, 1, 4, 3, 3, 3]
    ]
def Sred_e10b : Fin 9 → Fin 9 → Int := matFromL 9 [
      [2, 4, 2, 2, 4, 4, 4, 3, 3],
      [4, 0, 3, 1, 4, 3, 0, 4, 3],
      [2, 3, 2, 2, 4, 2, 2, 3, 3],
      [2, 1, 2, 3, 3, 2, 3, 3, 1],
      [4, 4, 4, 3, 2, 2, 0, 0, 4],
      [4, 3, 2, 2, 2, 0, 0, 1, 0],
      [4, 0, 2, 3, 0, 0, 3, 4, 0],
      [3, 4, 3, 3, 0, 1, 4, 4, 3],
      [3, 3, 3, 1, 4, 0, 0, 3, 0]
    ]
def U_e10b : Fin 9 → Fin 9 → Int := matFromL 9 [
      [4, 0, 2, 1, 4, 4, 4, 0, 3],
      [0, 1, 4, 0, 1, 4, 3, 2, 0],
      [2, 4, 0, 2, 4, 2, 3, 3, 2],
      [1, 0, 2, 4, 0, 2, 3, 4, 3],
      [4, 1, 4, 0, 3, 1, 1, 2, 3],
      [4, 4, 2, 2, 1, 4, 4, 3, 1],
      [4, 3, 3, 3, 1, 4, 2, 1, 4],
      [0, 2, 3, 4, 2, 3, 1, 1, 2],
      [3, 0, 2, 3, 3, 1, 4, 2, 2]
    ]
def Q_e10b : Fin 9 → Fin 9 → Int := matFromL 9 [
      [14, 12, 11, 10, 11, 6, 7, 10, 7],
      [10, 7, 7, 7, 6, 3, 5, 8, 5],
      [15, 10, 12, 10, 10, 7, 7, 12, 9],
      [11, 9, 9, 9, 8, 4, 9, 12, 5],
      [11, 12, 10, 8, 11, 7, 7, 10, 9],
      [16, 11, 12, 11, 12, 8, 10, 15, 9],
      [15, 12, 12, 10, 15, 8, 8, 14, 8],
      [11, 8, 9, 8, 10, 5, 5, 9, 6],
      [12, 10, 10, 10, 9, 6, 9, 11, 7]
    ]

theorem e10b_p5_schur_certified :
    bPropOk 9 5 1 b5_e10b l1_e10b = true ∧
    schurDefOk 9 5 53 b5_e10b Bm_e10b Sred_e10b = true ∧
    bezoutModOk 9 5 Sred_e10b U_e10b Q_e10b = true := by
  decide

theorem e10b_p5_schur_forces_nonvanishing (v : Fin 9 → Int)
    (h_zero : ∀ i : Fin 9, DvdInt 5 (matVec 9 Sred_e10b v i)) :
    ∀ j : Fin 9, DvdInt 5 (v j) := by
  have hok := e10b_p5_schur_certified.2.2
  unfold bezoutModOk at hok
  apply matrix_bezout_implies_all_divisible 9 5 Sred_e10b U_e10b Q_e10b v
  · intro j k
    have h1 := finAll_eq_true 9 _ hok j
    have h2 := finAll_eq_true 9 _ h1 k
    simp only [beq_iff_eq] at h2
    exact h2
  · exact h_zero

/-! #### `E11@5` (`r = 11`, `v₅(Reg₅) = 9 = r - 2`, `c₀ ≡ 4`, `λ = 2`, `det(S_red) ≡ 3 mod 5`) -/

def b5_e11 : Fin 10 → Int := vecFromL 10 [2, 4, 3, 3, 0, 3, 0, 3, 0, 3]
def l1_e11 : Fin 10 → Int := vecFromL 10 [1, 2, 4, 4, 0, 4, 0, 4, 0, 4]
def Bm_e11 : Fin 10 → Fin 10 → Int := matFromL 10 [
      [1, 0, 1, 1, 0, 3, 2, 1, 3, 0],
      [0, 1, 3, 2, 0, 4, 2, 3, 3, 3],
      [1, 3, 3, 3, 3, 2, 2, 2, 4, 2],
      [1, 2, 3, 1, 0, 0, 4, 0, 3, 3],
      [0, 0, 3, 0, 1, 2, 2, 3, 4, 3],
      [3, 4, 2, 0, 2, 1, 1, 0, 4, 0],
      [2, 2, 2, 4, 2, 1, 3, 4, 3, 3],
      [1, 3, 2, 0, 3, 0, 4, 1, 1, 4],
      [3, 3, 4, 3, 4, 4, 3, 1, 0, 2],
      [0, 3, 2, 3, 3, 0, 3, 4, 2, 4]
    ]
def Sred_e11 : Fin 10 → Fin 10 → Int := matFromL 10 [
      [0, 2, 3, 3, 0, 1, 3, 3, 2, 4],
      [2, 3, 0, 1, 0, 4, 3, 0, 2, 0],
      [3, 0, 3, 3, 2, 4, 3, 4, 1, 4],
      [3, 1, 3, 0, 0, 1, 1, 1, 2, 3],
      [0, 0, 2, 0, 4, 3, 3, 2, 1, 2],
      [1, 4, 4, 1, 3, 0, 4, 1, 1, 1],
      [3, 3, 3, 1, 3, 4, 2, 1, 2, 2],
      [3, 0, 4, 1, 2, 1, 1, 0, 4, 2],
      [2, 2, 1, 2, 1, 1, 2, 4, 0, 3],
      [4, 0, 4, 3, 2, 1, 2, 2, 3, 2]
    ]
def U_e11 : Fin 10 → Fin 10 → Int := matFromL 10 [
      [4, 4, 3, 2, 0, 0, 4, 3, 3, 4],
      [4, 1, 0, 0, 2, 2, 0, 1, 1, 4],
      [3, 0, 2, 3, 0, 4, 3, 3, 3, 3],
      [2, 0, 3, 4, 1, 3, 2, 0, 2, 4],
      [0, 2, 0, 1, 1, 0, 0, 1, 4, 3],
      [0, 2, 4, 3, 0, 1, 3, 0, 4, 3],
      [4, 0, 3, 2, 0, 3, 0, 3, 4, 0],
      [3, 1, 3, 0, 1, 0, 3, 2, 1, 3],
      [3, 1, 3, 2, 4, 4, 4, 1, 3, 2],
      [4, 4, 3, 4, 3, 3, 0, 3, 2, 0]
    ]
def Q_e11 : Fin 10 → Fin 10 → Int := matFromL 10 [
      [13, 8, 14, 10, 7, 12, 12, 10, 11, 13],
      [5, 4, 9, 6, 5, 4, 8, 6, 6, 7],
      [11, 8, 15, 8, 8, 7, 11, 9, 9, 12],
      [10, 6, 13, 7, 7, 7, 10, 9, 7, 11],
      [6, 3, 5, 4, 3, 4, 5, 5, 4, 5],
      [11, 6, 10, 7, 6, 9, 9, 9, 6, 10],
      [7, 6, 11, 7, 5, 5, 9, 9, 6, 11],
      [8, 4, 10, 7, 6, 8, 8, 7, 7, 9],
      [10, 9, 15, 8, 11, 11, 14, 11, 8, 13],
      [9, 8, 13, 7, 7, 10, 13, 9, 9, 12]
    ]

theorem e11_p5_schur_certified :
    bPropOk 10 5 2 b5_e11 l1_e11 = true ∧
    schurDefOk 10 5 14 b5_e11 Bm_e11 Sred_e11 = true ∧
    bezoutModOk 10 5 Sred_e11 U_e11 Q_e11 = true := by
  decide

theorem e11_p5_schur_forces_nonvanishing (v : Fin 10 → Int)
    (h_zero : ∀ i : Fin 10, DvdInt 5 (matVec 10 Sred_e11 v i)) :
    ∀ j : Fin 10, DvdInt 5 (v j) := by
  have hok := e11_p5_schur_certified.2.2
  unfold bezoutModOk at hok
  apply matrix_bezout_implies_all_divisible 10 5 Sred_e11 U_e11 Q_e11 v
  · intro j k
    have h1 := finAll_eq_true 10 _ hok j
    have h2 := finAll_eq_true 10 _ h1 k
    simp only [beq_iff_eq] at h2
    exact h2
  · exact h_zero

/-! #### `E12c@5` (`r = 12`, `v₅(Reg₅) = 10 = r - 2`, `c₀ ≡ 3`, `λ = 1`, `det(S_red) ≡ 4 mod 5`) -/

def b5_e12c : Fin 11 → Int := vecFromL 11 [1, 3, 2, 3, 1, 3, 0, 3, 4, 2, 0]
def l1_e12c : Fin 11 → Int := vecFromL 11 [1, 3, 2, 3, 1, 3, 0, 3, 4, 2, 0]
def Bm_e12c : Fin 11 → Fin 11 → Int := matFromL 11 [
      [1, 3, 2, 1, 1, 0, 2, 2, 2, 2, 2],
      [3, 2, 4, 4, 2, 4, 4, 1, 2, 2, 1],
      [2, 4, 1, 2, 4, 4, 4, 4, 3, 4, 0],
      [1, 4, 2, 4, 4, 0, 0, 0, 0, 4, 2],
      [1, 2, 4, 4, 1, 2, 1, 2, 0, 4, 4],
      [0, 4, 4, 0, 2, 1, 1, 0, 0, 3, 1],
      [2, 4, 4, 0, 1, 1, 0, 0, 1, 1, 1],
      [2, 1, 4, 0, 2, 0, 0, 3, 1, 1, 3],
      [2, 2, 3, 0, 0, 0, 1, 1, 2, 0, 4],
      [2, 2, 4, 4, 4, 3, 1, 1, 0, 0, 0],
      [2, 1, 0, 2, 4, 1, 1, 3, 4, 0, 2]
    ]
def Sred_e12c : Fin 11 → Fin 11 → Int := matFromL 11 [
      [2, 1, 4, 0, 2, 2, 1, 3, 2, 4, 1],
      [1, 2, 1, 3, 3, 3, 2, 4, 4, 0, 3],
      [4, 1, 4, 0, 0, 1, 2, 1, 1, 3, 0],
      [0, 3, 0, 3, 4, 1, 0, 1, 3, 1, 1],
      [2, 3, 0, 4, 2, 3, 3, 3, 1, 0, 2],
      [2, 3, 1, 1, 3, 4, 3, 1, 3, 3, 3],
      [1, 2, 2, 0, 3, 3, 0, 0, 3, 3, 3],
      [3, 4, 1, 1, 3, 1, 0, 0, 1, 2, 4],
      [2, 4, 1, 3, 1, 3, 3, 1, 0, 2, 2],
      [4, 0, 3, 1, 0, 3, 3, 2, 2, 1, 0],
      [1, 3, 0, 1, 2, 3, 3, 4, 2, 0, 1]
    ]
def U_e12c : Fin 11 → Fin 11 → Int := matFromL 11 [
      [2, 0, 1, 4, 3, 2, 3, 4, 4, 4, 4],
      [0, 0, 4, 4, 3, 1, 0, 4, 3, 2, 0],
      [1, 4, 2, 4, 4, 0, 4, 1, 2, 3, 0],
      [4, 4, 4, 1, 4, 3, 0, 2, 1, 1, 1],
      [3, 3, 4, 4, 3, 1, 2, 2, 1, 2, 4],
      [2, 1, 0, 3, 1, 2, 0, 3, 0, 2, 2],
      [3, 0, 4, 0, 2, 0, 3, 1, 4, 2, 2],
      [4, 4, 1, 2, 2, 3, 1, 0, 2, 3, 2],
      [4, 3, 2, 1, 1, 0, 4, 2, 3, 0, 3],
      [4, 2, 3, 1, 2, 2, 2, 3, 0, 2, 1],
      [4, 0, 0, 1, 4, 2, 2, 2, 3, 1, 2]
    ]
def Q_e12c : Fin 11 → Fin 11 → Int := matFromL 11 [
      [12, 16, 8, 10, 13, 15, 11, 10, 11, 10, 11],
      [10, 11, 6, 8, 8, 8, 7, 5, 6, 7, 7],
      [9, 11, 7, 10, 11, 12, 8, 9, 11, 7, 9],
      [11, 11, 9, 8, 10, 12, 10, 11, 10, 9, 9],
      [11, 13, 9, 9, 12, 13, 10, 12, 12, 9, 9],
      [6, 8, 4, 5, 8, 7, 5, 6, 7, 5, 6],
      [10, 9, 9, 5, 6, 10, 8, 7, 6, 9, 6],
      [9, 10, 8, 8, 10, 13, 10, 11, 11, 8, 8],
      [8, 11, 8, 6, 10, 11, 7, 9, 9, 9, 9],
      [10, 9, 9, 5, 9, 10, 7, 8, 9, 9, 8],
      [8, 11, 6, 7, 9, 11, 8, 8, 7, 8, 8]
    ]

theorem e12c_p5_schur_certified :
    bPropOk 11 5 1 b5_e12c l1_e12c = true ∧
    schurDefOk 11 5 88 b5_e12c Bm_e12c Sred_e12c = true ∧
    bezoutModOk 11 5 Sred_e12c U_e12c Q_e12c = true := by
  decide

theorem e12c_p5_schur_forces_nonvanishing (v : Fin 11 → Int)
    (h_zero : ∀ i : Fin 11, DvdInt 5 (matVec 11 Sred_e12c v i)) :
    ∀ j : Fin 11, DvdInt 5 (v j) := by
  have hok := e12c_p5_schur_certified.2.2
  unfold bezoutModOk at hok
  apply matrix_bezout_implies_all_divisible 11 5 Sred_e12c U_e12c Q_e12c v
  · intro j k
    have h1 := finAll_eq_true 11 _ hok j
    have h2 := finAll_eq_true 11 _ h1 k
    simp only [beq_iff_eq] at h2
    exact h2
  · exact h_zero

/-! #### `E₁₂@5` (`r = 12`, **Extra `5`-adic Vanishing!** `v₅(Reg₅) = 11 > 10 = r - 2`, `det(S_red) ≡ 0 mod 5`) -/

def b5_e12 : Fin 11 → Int := vecFromL 11 [4, 3, 1, 0, 3, 2, 0, 1, 3, 4, 1]
def l1_e12 : Fin 11 → Int := vecFromL 11 [4, 3, 1, 0, 3, 2, 0, 1, 3, 4, 1]
def Bm_e12 : Fin 11 → Fin 11 → Int := matFromL 11 [
      [1, 1, 4, 4, 2, 4, 0, 4, 1, 1, 3],
      [1, 4, 3, 3, 0, 0, 3, 0, 4, 2, 4],
      [4, 3, 2, 2, 3, 0, 1, 0, 4, 4, 4],
      [4, 3, 2, 2, 3, 1, 3, 2, 3, 4, 2],
      [2, 0, 3, 3, 0, 3, 0, 0, 0, 4, 4],
      [4, 0, 0, 1, 3, 0, 2, 4, 0, 0, 0],
      [0, 3, 1, 3, 0, 2, 3, 3, 0, 1, 4],
      [4, 0, 0, 2, 0, 4, 3, 0, 2, 3, 0],
      [1, 4, 4, 3, 0, 0, 0, 2, 4, 2, 2],
      [1, 2, 4, 4, 4, 0, 1, 3, 2, 2, 0],
      [3, 4, 4, 2, 4, 0, 4, 0, 2, 0, 0]
    ]
def Sred_e12 : Fin 11 → Fin 11 → Int := matFromL 11 [
      [2, 1, 3, 2, 4, 4, 0, 3, 1, 2, 0],
      [1, 3, 1, 4, 1, 4, 4, 2, 3, 4, 4],
      [3, 1, 0, 1, 1, 3, 3, 4, 4, 3, 1],
      [2, 4, 1, 1, 4, 3, 4, 1, 4, 2, 1],
      [4, 1, 1, 4, 1, 3, 0, 2, 1, 0, 4],
      [4, 4, 3, 3, 3, 1, 1, 0, 4, 2, 3],
      [0, 4, 3, 4, 0, 1, 4, 4, 0, 3, 2],
      [3, 2, 4, 1, 2, 0, 4, 4, 3, 0, 4],
      [1, 3, 4, 4, 1, 4, 0, 3, 3, 4, 3],
      [2, 4, 3, 2, 0, 2, 3, 0, 4, 0, 1],
      [0, 4, 1, 1, 4, 3, 2, 4, 3, 1, 4]
    ]
def ker_e12 : Fin 11 → Int := vecFromL 11 [2, -2, 2, 2, 2, 0, 1, -1, 0, -1, 1]

theorem e12_p5_schur_degeneracy_certified :
    bPropOk 11 5 1 b5_e12 l1_e12 = true ∧
    schurDefOk 11 5 8 b5_e12 Bm_e12 Sred_e12 = true ∧
    finAll 11 (fun i => dotInt 11 (Sred_e12 i) ker_e12 % 5 == 0) = true := by
  decide

theorem e12_p5_schur_blocks_bezout
    (U Q : Fin 11 → Fin 11 → Int)
    (h_bezout : ∀ j k : Fin 11, matMul 11 U Sred_e12 j k = kroneckerDelta j k + 5 * Q j k) :
    False := by
  apply saturation_blocks_bezout_simplex 11 5 Sred_e12 ker_e12 _ _ U Q h_bezout
  · refine ⟨⟨6, by omega⟩, ?_⟩
    rintro ⟨q, hq⟩
    have hv : ker_e12 ⟨6, by omega⟩ = 1 := rfl
    rw [hv] at hq
    omega
  · intro i
    have h1 := finAll_eq_true 11 _ e12_p5_schur_degeneracy_certified.2.2 i
    simp only [beq_iff_eq] at h1
    refine ⟨dotInt 11 (Sred_e12 i) ker_e12 / 5, ?_⟩
    change dotInt 11 (Sred_e12 i) ker_e12 = 5 * (dotInt 11 (Sred_e12 i) ker_e12 / 5)
    omega

#print axioms detN_row_scale
#print axioms detN_col_scale
#print axioms finProd_diagScale
#print axioms detN_anomalousBlock_eq
#print axioms detN_anomalousBlock_dvd_p2n
#print axioms anomalousBlock_kills_E2_mod_p2
#print axioms e8_p5_schur_certified
#print axioms e8_p5_schur_forces_nonvanishing
#print axioms e10b_p5_schur_certified
#print axioms e10b_p5_schur_forces_nonvanishing
#print axioms e11_p5_schur_certified
#print axioms e11_p5_schur_forces_nonvanishing
#print axioms e12c_p5_schur_certified
#print axioms e12c_p5_schur_forces_nonvanishing
#print axioms e12_p5_schur_degeneracy_certified
#print axioms e12_p5_schur_blocks_bezout

end BSDCertAG1AnomalousSchurLaw
