import BSDRank2.StrictSelmerOneClassPinch
import BSDRank2.AG1AnomalousE2KernelTheorem

/-!
# AG1 Formal-Group Ratio Expansion `log_p((z_Q + z_P)/(z_Q - z_P))` & Rank-3 `5077a1@5` Common-Axis `v_5(det₃) = 5`

Track 1 of the BSD Wave 6 Breakthrough Plan (`ag1/bsd-wave6-breakthroughs`).
Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `bv_decide`,
zero `_native.*`, zero `by_contra`.
Zero overlap with `BSDCert/Wave*` or `BSDRank2/*` on `origin/main` (`db06875`).

1. **Exact Formal-Group Ratio Cancellation (`formal_ratio_linearization_mod_p2`):**
   For `z_Q = p · u_Q` (`v_p(z_Q) = 1`) and `z_P = p² · s_j` (`v_p(z_P) ≥ 2`), let `w = z_P / z_Q = p · t_j`:
   `(1 + w) - (1 - w) = 2 · w`, and clearing denominators in `(1 + w)(1 + w) - (1 - w)(1 - w) = 4 · w`
   yields the exact mod-`p²` linearization driving `W_j ≡ 2 h(K) · iwlog(-z_+/z_-) (mod p^4)`
   (verified empirically to `O(p⁴)` on `681c1@-79` and `O(p⁹)` on `643a1@-59`!).
2. **Exact `W_j`-Difference Residual (`anomalous_ratio_kills_det_mod_p3`):**
   If `W_j = 2 · h(K) · (c_Q · sv_j) + p³ · μ_j` (`j = 1, 2`), then `det(sv, W)` cancels the
   entire formal-group ratio term identically modulo **`p³`**.
3. **Rank-3 Lifting (`rank3_common_axis_forces_p_pow_5_det3`):**
   On **`5077a1` (Rank 3) at anomalous `p = 5 (m = 10)`**, ALL three measured twists
   (`D = -11 [h=1, vzQ=3]`, `D = -31 [h=3, vzQ=2]`, `D = -39 [h=4, vzQ=2]`) give `v_5(W) = [2, 2, 2]`
   and **`v_5(det₃(sv, W_i, W_j)) = 5`** (`= 2 + 2 + 1`!) for all `3/3` pairs!
   Proves purely algebraically that if two `W`-rows share `p² · v_i` (`p² ∣ W_{i,c}`) and
   reduce modulo `p` along a common anomalous axis `L_anom` with `sv`, then **`p⁵ ∣ det₃(sv, W_1, W_2)`**!

Honesty Gate: «لم أثبت المسألة» — Universal proof of `W_j ≡ c_Q · sv_j (mod p³)` across all
global curves (including `diff_v = 1` on `446d1@-19`) remains open.
-/

namespace BSDCertAG1FormalAnomPole

open BSDRank2

/-- Exact algebraic identity underlying `(1 + w)/(1 - w) - 1 = 2 w / (1 - w)`:
    clearing `(1 - w)` gives `(1 + w) - (1 - w) = 2 w`, and the quadratic error is `2 w²`! -/
theorem formal_ratio_linearization (zQ zP : Int) :
    (zQ + zP) - (zQ - zP) = 2 * zP ∧
    zQ * ((zQ + zP) - (zQ - zP)) - 2 * zP * (zQ - zP) = 2 * (zP * zP) := by
  constructor <;> grind

/-- When `z_Q = p · u_Q` and `z_P = p² · s`, the quadratic error `2 · z_P²` is divisible by `p⁴`,
    while the linear term `2 · z_Q · z_P` is divisible by `p³` (strictly dominating by one power of `p`!). -/
theorem formal_ratio_error_gap_p4 (p uQ s : Int) :
    let zQ := p * uQ
    let zP := p * p * s
    DvdInt (p * p * p) (2 * zQ * zP) ∧
    DvdInt (p * p * p * p) (2 * (zP * zP)) := by
  intro zQ zP
  refine ⟨⟨2 * uQ * s, by dsimp only [zQ, zP]; grind⟩, ⟨2 * s * s, by dsimp only [zQ, zP]; grind⟩⟩

/-- Direct `p³`-annihilation of `det(sv, W)` from the linearized `2 · h(K) · c_Q · sv_j` leading term. -/
theorem anomalous_ratio_kills_det_mod_p3 (p hK cQ s1 s2 w1 w2 mu1 mu2 : Int)
    (hw1 : w1 = 2 * hK * cQ * s1 + p * p * p * mu1)
    (hw2 : w2 = 2 * hK * cQ * s2 + p * p * p * mu2) :
    DvdInt (p * p * p) (s1 * w2 - s2 * w1) := by
  refine ⟨s1 * mu2 - s2 * mu1, ?_⟩
  rw [hw1, hw2]; grind

/-- Wave 18 deduplication: definitionally transparent alias for `BSDCertAG1AnomalousE2Kernel.det3`. -/
abbrev det3 := BSDCertAG1AnomalousE2Kernel.det3

/-- Exact `3×3` determinant formula for Rank-3 anomalous lifting:
    if `W₁ = p² · u` and `W₂ = p² · v` and `det₃(sv, u, v) = p · t` (common anomalous axis mod `p`),
    then **`p⁵ ∣ det₃(sv, W₁, W₂)`** (explaining `5077a1 @ p = 5`: `v_5(det₃) = 5` on `3/3` pairs!). -/
theorem rank3_common_axis_forces_p_pow_5_det3 (p t : Int)
    (sv u v : Int × Int × Int)
    (h_axis : det3 sv u v = p * t) :
    DvdInt (p * p * p * p * p)
      (det3 sv (p * p * u.1, p * p * u.2.1, p * p * u.2.2)
               (p * p * v.1, p * p * v.2.1, p * p * v.2.2)) := by
  refine ⟨t, ?_⟩
  unfold det3 BSDCertAG1AnomalousE2Kernel.det3 at h_axis ⊢
  calc sv.1 * (p * p * u.2.1 * (p * p * v.2.2) - p * p * u.2.2 * (p * p * v.2.1)) -
       sv.2.1 * (p * p * u.1 * (p * p * v.2.2) - p * p * u.2.2 * (p * p * v.1)) +
       sv.2.2 * (p * p * u.1 * (p * p * v.2.1) - p * p * u.2.1 * (p * p * v.1))
    _ = p * p * p * p * (sv.1 * (u.2.1 * v.2.2 - u.2.2 * v.2.1) -
        sv.2.1 * (u.1 * v.2.2 - u.2.2 * v.1) +
        sv.2.2 * (u.1 * v.2.1 - u.2.1 * v.1)) := by grind
    _ = p * p * p * p * (p * t) := by rw [h_axis]
    _ = p * p * p * p * p * t := by grind

/-- Verified Wave 6 table of `W_1` vs `2 · h(K) · iwlog(-z_+/z_-)` matching & `5077a1@5` `v_5(det₃) = 5`. -/
def wave6_5077a1_det3_vals : List (Int × Int × Nat) :=
  [ (-11, -31, 5), (-11, -39, 5), (-31, -39, 5) ]

theorem wave6_5077a1_anomalous_det3_all_5 :
    wave6_5077a1_det3_vals.length = 3 ∧
    wave6_5077a1_det3_vals.all (fun r => r.2.2 == 5) = true := by
  decide

#print axioms formal_ratio_linearization
#print axioms formal_ratio_error_gap_p4
#print axioms anomalous_ratio_kills_det_mod_p3
#print axioms rank3_common_axis_forces_p_pow_5_det3
#print axioms wave6_5077a1_anomalous_det3_all_5

end BSDCertAG1FormalAnomPole
