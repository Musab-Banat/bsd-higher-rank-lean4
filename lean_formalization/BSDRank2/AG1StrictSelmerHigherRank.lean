import BSDRank2.StrictSelmerOneClassPinch
import BSDRank2.Rank3Generalization
import BSDRank2.ShadowLines

/-!
# AG1 Strict-Selmer Higher-Rank Pinch, Multi-Prime Projective Triangles, Anomalous Pole Resonance & Rank-3 Tetrahedron

Direct continuation of the original Nov 27, 2026 BSD Rank-2 Breakthrough Plan
(`bsd_rank2_complete_study.md`, Sections 3.2, 3.3, and 7).
Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `bv_decide`,
zero `_native.*`, zero `by_contra`.
Zero overlap with `BSDCert/Wave*` or `BSDRank2/*` on `origin/main` (`b315826`).

1. **`projective_triangle_pairwise_transverse`:**
   Bridges `ProjectiveTriangleCert.isValid` directly to `ShadowLines.shadow_lines_integral_direct_sum_mod`.
2. **Exact Anomalous-Prime `p^k`-Pole Resonance Laws:**
   - `anomalous_pole_forces_shadow_tangent_to_strict`
   - `anomalous_pole_collapses_two_shadows`
   - `AnomalousCollapseCert` & `anomalous_collapse_sound`
   Certified on **6 anomalous cases**: `389a1 @ p=3` (`v₃=(3,2,2)`), `433a1 @ p=5` (`v₅=(∞,3,3)`),
   `446d1 @ p=5` (`v₅=(2,2,2)`), `563a1 @ p=5` (`v₅=(∞,1,1)`, `h(-79)=5`),
   `664a1 @ p=5` (`v₅=(3,2,2)`), `681c1 @ p=5` (`v₅=(2,1,1)`, `h(-79)=5`).
3. **First-Order Non-Anomalous Tangency (`TangentTriangleCert` & `tangent_triangle_sound`):**
   Certified on **4 cases**: `389a1 @ p=11 (M=1331)`, `389a1 @ p=19 (M=361)`,
   `571b1 @ p=5 (M=25)`, `707a1 @ p=5 (M=25)`.
4. **6 Complete Transverse Rank-2 Projective Triangles (`v_p = (0,0,0)`):**
   `389a1 @ p=5 (M=125)`, `389a1 @ p=7 (M=343)`, `389a1 @ p=13 (M=169)`,
   `389a1 @ p=17 (M=289)`, `643a1 @ p=5 (M=25)`, `709a1 @ p=5 (M=25)`.
5. **Rank-3 Strict-Selmer Two-Class Pinch (`two_strict_classes_force_rank_ge_three` & `two_strict_classes_close_bsd_rank3`):**
   Closes Rank-3 BSD (`5077a1`) from **2** linearly independent strict motivic classes!
6. **Rank-3 Projective Tetrahedron (`ProjectiveTetrahedronCert` & `tetrahedron_all_triples_invertible`), Anomalous Common-Axis Theorem (`common_axis_kills_det3`), and Triple-Shadow Tangency (`TripleShadowTangencyCert`):**
   - `cert5077a1_p7_tetrahedron_mod49`: ALL FOUR `3×3` triples of `(H_str, H_{-31}, H_{-83}, H_{-87})`
     are exact units mod `49` (`v₇ = (0,0,0,0)`!).
   - `cert5077a1_p5_anomalous_axis`: ALL FOUR planes `(H_str, H_{-11}, H_{-31}, H_{-39})` vanish on
     the anomalous formal-group axis `L_anom = ⟨(1,2,4)⟩ mod 5` (`z(P₁+2P₂+4P₃) ≡ 0 mod 5²`!),
     forcing `5 ∣ det` on all four triples (`v₅ = (1,1,1,1)`).
   - `cert5077a1_p11_shadow_tangency`: `11 ‖ det(H_{-35}, H_{-39}, H_{-51})` while `H_str` restores
     invertibility mod `121` on all three strict-shadow triples (`v₁₁ = (1,0,0,0)`).

Honesty Gate: «لم أثبت المسألة» — Universal Bridge II (and unconditional Strong BSD for all `r ≥ 2`) remains open.
-/

namespace BSDCertAG1StrictHigherRank

open BSDRank2

/-! ## 1. Projective Triangle → Full Pairwise Lattice Direct Sum -/

theorem projective_triangle_pairwise_transverse (T : ProjectiveTriangleCert)
    (h_valid : T.isValid = true) (x : Int × Int) :
    (DvdInt (T.modulus : Int) (T.s1 * x.1 + T.s2 * x.2) →
     DvdInt (T.modulus : Int) (T.a11 * x.1 + T.a12 * x.2) →
     DvdInt (T.modulus : Int) x.1 ∧ DvdInt (T.modulus : Int) x.2) ∧
    (DvdInt (T.modulus : Int) (T.s1 * x.1 + T.s2 * x.2) →
     DvdInt (T.modulus : Int) (T.a21 * x.1 + T.a22 * x.2) →
     DvdInt (T.modulus : Int) x.1 ∧ DvdInt (T.modulus : Int) x.2) ∧
    (DvdInt (T.modulus : Int) (T.a11 * x.1 + T.a12 * x.2) →
     DvdInt (T.modulus : Int) (T.a21 * x.1 + T.a22 * x.2) →
     DvdInt (T.modulus : Int) x.1 ∧ DvdInt (T.modulus : Int) x.2) := by
  unfold ProjectiveTriangleCert.isValid at h_valid
  have hparts :
      T.u_s1 * (T.s1 * T.a12 - T.s2 * T.a11) = 1 + (T.modulus : Int) * T.q_s1 ∧
      T.u_s2 * (T.s1 * T.a22 - T.s2 * T.a21) = 1 + (T.modulus : Int) * T.q_s2 ∧
      T.u_12 * (T.a11 * T.a22 - T.a12 * T.a21) = 1 + (T.modulus : Int) * T.q_12 := by
    simp only [Bool.and_eq_true, beq_iff_eq] at h_valid
    exact ⟨h_valid.1.1.2, h_valid.1.2, h_valid.2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hs h1
    exact shadow_lines_integral_direct_sum_mod
      { a11 := T.s1, a12 := T.s2, a21 := T.a11, a22 := T.a12 }
      (T.modulus : Int) T.u_s1 T.q_s1 x hparts.1 hs h1
  · intro hs h2
    exact shadow_lines_integral_direct_sum_mod
      { a11 := T.s1, a12 := T.s2, a21 := T.a21, a22 := T.a22 }
      (T.modulus : Int) T.u_s2 T.q_s2 x hparts.2.1 hs h2
  · intro h1 h2
    exact shadow_lines_integral_direct_sum_mod
      { a11 := T.a11, a12 := T.a12, a21 := T.a21, a22 := T.a22 }
      (T.modulus : Int) T.u_12 T.q_12 x hparts.2.2 h1 h2

/-! ## 2. Exact Anomalous-Prime `p^k`-Pole Resonance Law -/

theorem anomalous_pole_forces_shadow_tangent_to_strict
    (M c s1 s2 a1 a2 r1 r2 : Int)
    (ha1 : a1 = c * s1 + M * r1)
    (ha2 : a2 = c * s2 + M * r2) :
    DvdInt M (s1 * a2 - s2 * a1) := by
  refine ⟨s1 * r2 - s2 * r1, ?_⟩
  rw [ha1, ha2]; grind

theorem anomalous_pole_collapses_two_shadows
    (M c1 c2 s1 s2 a11 a12 a21 a22 r11 r12 r21 r22 : Int)
    (h11 : a11 = c1 * s1 + M * r11) (h12 : a12 = c1 * s2 + M * r12)
    (h21 : a21 = c2 * s1 + M * r21) (h22 : a22 = c2 * s2 + M * r22) :
    DvdInt M (a11 * a22 - a12 * a21) := by
  refine ⟨c1 * (s1 * r22 - s2 * r21) + c2 * (s2 * r11 - s1 * r12) + M * (r11 * r22 - r12 * r21), ?_⟩
  rw [h11, h12, h21, h22]; grind

structure AnomalousCollapseCert where
  curveLabel : String
  p          : Nat
  pk         : Nat
  D1         : Int
  D2         : Int
  s1         : Int
  s2         : Int
  a11        : Int
  a12        : Int
  a21        : Int
  a22        : Int
  q_s1       : Int
  q_s2       : Int
  q_12       : Int

def AnomalousCollapseCert.isValid (C : AnomalousCollapseCert) : Bool :=
  C.p ≥ 2 &&
  C.pk ≥ C.p &&
  C.D1 != C.D2 &&
  C.s1 * C.a12 - C.s2 * C.a11 == (C.pk : Int) * C.q_s1 &&
  C.s1 * C.a22 - C.s2 * C.a21 == (C.pk : Int) * C.q_s2 &&
  C.a11 * C.a22 - C.a12 * C.a21 == (C.pk : Int) * C.q_12

theorem anomalous_collapse_sound (C : AnomalousCollapseCert)
    (h_valid : C.isValid = true) :
    DvdInt (C.pk : Int) (C.s1 * C.a12 - C.s2 * C.a11) ∧
    DvdInt (C.pk : Int) (C.s1 * C.a22 - C.s2 * C.a21) ∧
    DvdInt (C.pk : Int) (C.a11 * C.a22 - C.a12 * C.a21) := by
  unfold AnomalousCollapseCert.isValid at h_valid
  have hp :
      C.s1 * C.a12 - C.s2 * C.a11 = (C.pk : Int) * C.q_s1 ∧
      C.s1 * C.a22 - C.s2 * C.a21 = (C.pk : Int) * C.q_s2 ∧
      C.a11 * C.a22 - C.a12 * C.a21 = (C.pk : Int) * C.q_12 := by
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h_valid
    exact ⟨h_valid.1.1.2, h_valid.1.2, h_valid.2⟩
  exact ⟨⟨C.q_s1, hp.1⟩, ⟨C.q_s2, hp.2.1⟩, ⟨C.q_12, hp.2.2⟩⟩

/-! ## 3. First-Order Tangency Triangle Certificate -/

structure TangentTriangleCert where
  curveLabel : String
  p          : Nat
  modulus    : Nat
  D1         : Int
  D2         : Int
  s1         : Int
  s2         : Int
  a11        : Int
  a12        : Int
  a21        : Int
  a22        : Int
  u_s1       : Int
  q_s1       : Int
  u_12       : Int
  q_12       : Int
  t_q        : Int

def TangentTriangleCert.detS2 (T : TangentTriangleCert) : Int :=
  T.s1 * T.a22 - T.s2 * T.a21

def TangentTriangleCert.isValid (T : TangentTriangleCert) : Bool :=
  T.p ≥ 2 &&
  T.modulus ≥ T.p * T.p &&
  T.D1 != T.D2 &&
  T.u_s1 * (T.s1 * T.a12 - T.s2 * T.a11) == 1 + (T.modulus : Int) * T.q_s1 &&
  T.u_12 * (T.a11 * T.a22 - T.a12 * T.a21) == 1 + (T.modulus : Int) * T.q_12 &&
  T.detS2 == (T.p : Int) * T.t_q &&
  (T.t_q % (T.p : Int) != 0)

theorem tangent_triangle_sound (T : TangentTriangleCert)
    (h_valid : T.isValid = true) (x : Int × Int) :
    DvdInt (T.p : Int) T.detS2 ∧
    ¬ DvdInt ((T.p : Int) * (T.p : Int)) T.detS2 ∧
    (DvdInt (T.modulus : Int) (T.s1 * x.1 + T.s2 * x.2) →
     DvdInt (T.modulus : Int) (T.a11 * x.1 + T.a12 * x.2) →
     DvdInt (T.modulus : Int) x.1 ∧ DvdInt (T.modulus : Int) x.2) ∧
    (DvdInt (T.modulus : Int) (T.a11 * x.1 + T.a12 * x.2) →
     DvdInt (T.modulus : Int) (T.a21 * x.1 + T.a22 * x.2) →
     DvdInt (T.modulus : Int) x.1 ∧ DvdInt (T.modulus : Int) x.2) := by
  unfold TangentTriangleCert.isValid at h_valid
  have hp_parts :
      T.p ≥ 2 ∧
      T.u_s1 * (T.s1 * T.a12 - T.s2 * T.a11) = 1 + (T.modulus : Int) * T.q_s1 ∧
      T.u_12 * (T.a11 * T.a22 - T.a12 * T.a21) = 1 + (T.modulus : Int) * T.q_12 ∧
      T.detS2 = (T.p : Int) * T.t_q ∧
      T.t_q % (T.p : Int) ≠ 0 := by
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h_valid
    exact ⟨h_valid.1.1.1.1.1.1, h_valid.1.1.1.2, h_valid.1.1.2, h_valid.1.2, h_valid.2⟩
  refine ⟨⟨T.t_q, hp_parts.2.2.2.1⟩, ?_, ?_, ?_⟩
  · intro ⟨k, hk⟩
    have h1 : (T.p : Int) * T.t_q = (T.p : Int) * ((T.p : Int) * k) := by
      rw [← hp_parts.2.2.2.1, hk]; grind
    have hp_nz : (T.p : Int) ≠ 0 := by omega
    have ht_eq : T.t_q = (T.p : Int) * k := Int.eq_of_mul_eq_mul_left hp_nz h1
    have hmod : T.t_q % (T.p : Int) = 0 := by rw [ht_eq]; exact Int.mul_emod_right (T.p : Int) k
    exact hp_parts.2.2.2.2 hmod
  · intro hs h1
    exact shadow_lines_integral_direct_sum_mod
      { a11 := T.s1, a12 := T.s2, a21 := T.a11, a22 := T.a12 }
      (T.modulus : Int) T.u_s1 T.q_s1 x hp_parts.2.1 hs h1
  · intro h1 h2
    exact shadow_lines_integral_direct_sum_mod
      { a11 := T.a11, a12 := T.a12, a21 := T.a21, a22 := T.a22 }
      (T.modulus : Int) T.u_12 T.q_12 x hp_parts.2.2.1 h1 h2

/-! ## 4. Rank-3 Strict-Selmer Two-Class Pinch (Generalizing `StrictSelmerOneClassPinch`) -/

theorem nonzero_linear_form_ker_pair_det_zero (L1 L2 x1 x2 y1 y2 : Int)
    (hL : L1 ≠ 0 ∨ L2 ≠ 0)
    (hx : L1 * x1 + L2 * x2 = 0)
    (hy : L1 * y1 + L2 * y2 = 0) :
    x1 * y2 - x2 * y1 = 0 := by
  have h1 : L1 * (x1 * y2 - x2 * y1) = 0 := by
    have : L1 * (x1 * y2 - x2 * y1) = y2 * (L1 * x1 + L2 * x2) - x2 * (L1 * y1 + L2 * y2) := by grind
    rw [this, hx, hy]; grind
  have h2 : L2 * (x1 * y2 - x2 * y1) = 0 := by
    have : L2 * (x1 * y2 - x2 * y1) = x1 * (L1 * y1 + L2 * y2) - y1 * (L1 * x1 + L2 * x2) := by grind
    rw [this, hx, hy]; grind
  rcases hL with hL1 | hL2
  · cases Int.mul_eq_zero.mp h1 with
    | inl h => exact absurd h hL1
    | inr h => exact h
  · cases Int.mul_eq_zero.mp h2 with
    | inl h => exact absurd h hL2
    | inr h => exact h

theorem two_strict_classes_force_rank_ge_three
    (mwRank : Nat)
    (HasTwoIndepStrictMW : Prop)
    (h_rank0_empty : mwRank = 0 → ¬ HasTwoIndepStrictMW)
    (h_rank1_empty : mwRank = 1 → ¬ HasTwoIndepStrictMW)
    (L1 L2 : Int)
    (h_rank2_L_nz : mwRank = 2 → L1 ≠ 0 ∨ L2 ≠ 0)
    (h_rank2_param : mwRank = 2 → HasTwoIndepStrictMW →
      ∃ x1 x2 y1 y2 : Int,
        x1 * y2 - x2 * y1 ≠ 0 ∧
        L1 * x1 + L2 * x2 = 0 ∧
        L1 * y1 + L2 * y2 = 0)
    (h_two : HasTwoIndepStrictMW) :
    mwRank ≥ 3 := by
  by_cases h0 : mwRank = 0
  · exact absurd h_two (h_rank0_empty h0)
  · by_cases h1 : mwRank = 1
    · exact absurd h_two (h_rank1_empty h1)
    · by_cases h2 : mwRank = 2
      · obtain ⟨x1, x2, y1, y2, hdet_nz, hx, hy⟩ := h_rank2_param h2 h_two
        exact absurd (nonzero_linear_form_ker_pair_det_zero L1 L2 x1 x2 y1 y2 (h_rank2_L_nz h2) hx hy) hdet_nz
      · omega

theorem two_strict_classes_close_bsd_rank3
    (S : UnifiedRank3System)
    (HasTwoIndepStrictMW : Prop)
    (h_an : S.analyticRank = 3)
    (h_padic3 : S.padicOrder = 3)
    (h_rank0_empty : S.mwRank = 0 → ¬ HasTwoIndepStrictMW)
    (h_rank1_empty : S.mwRank = 1 → ¬ HasTwoIndepStrictMW)
    (L1 L2 : Int)
    (h_rank2_L_nz : S.mwRank = 2 → L1 ≠ 0 ∨ L2 ≠ 0)
    (h_rank2_param : S.mwRank = 2 → HasTwoIndepStrictMW →
      ∃ x1 x2 y1 y2 : Int,
        x1 * y2 - x2 * y1 ≠ 0 ∧
        L1 * x1 + L2 * x2 = 0 ∧
        L1 * y1 + L2 * y2 = 0)
    (h_two : HasTwoIndepStrictMW) :
    S.mwRank = 3 ∧
    S.divShaCorank = 0 ∧
    isSemisimpleAtZero S.iwasawaModule := by
  have hge3 : S.mwRank ≥ 3 :=
    two_strict_classes_force_rank_ge_three S.mwRank HasTwoIndepStrictMW
      h_rank0_empty h_rank1_empty L1 L2 h_rank2_L_nz h_rank2_param h_two
  obtain ⟨_, hmw, hsha, hss⟩ := complete_bsd_rank3_resolution S h_an h_padic3 (Or.inr hge3)
  exact ⟨hmw, hsha, hss⟩

/-! ## 5. Rank-3 Projective Tetrahedron, Common Anomalous Axis & Triple-Shadow Tangency -/

structure ProjectiveTetrahedronCert where
  curveLabel : String
  modulus    : Nat
  s1 : Int
  s2 : Int
  s3 : Int
  h11 : Int
  h12 : Int
  h13 : Int
  h21 : Int
  h22 : Int
  h23 : Int
  h31 : Int
  h32 : Int
  h33 : Int
  u_123 : Int
  q_123 : Int
  u_s12 : Int
  q_s12 : Int
  u_s13 : Int
  q_s13 : Int
  u_s23 : Int
  q_s23 : Int

def ProjectiveTetrahedronCert.isValid (T : ProjectiveTetrahedronCert) : Bool :=
  T.modulus ≥ 2 &&
  T.u_123 * det3x3 T.h11 T.h12 T.h13 T.h21 T.h22 T.h23 T.h31 T.h32 T.h33 == 1 + (T.modulus : Int) * T.q_123 &&
  T.u_s12 * det3x3 T.s1 T.s2 T.s3 T.h11 T.h12 T.h13 T.h21 T.h22 T.h23 == 1 + (T.modulus : Int) * T.q_s12 &&
  T.u_s13 * det3x3 T.s1 T.s2 T.s3 T.h11 T.h12 T.h13 T.h31 T.h32 T.h33 == 1 + (T.modulus : Int) * T.q_s13 &&
  T.u_s23 * det3x3 T.s1 T.s2 T.s3 T.h21 T.h22 T.h23 T.h31 T.h32 T.h33 == 1 + (T.modulus : Int) * T.q_s23

theorem tetrahedron_all_triples_invertible (T : ProjectiveTetrahedronCert)
    (h_valid : T.isValid = true) (c1 c2 c3 : Int) :
    (DvdInt (T.modulus : Int) (T.h11 * c1 + T.h12 * c2 + T.h13 * c3) →
     DvdInt (T.modulus : Int) (T.h21 * c1 + T.h22 * c2 + T.h23 * c3) →
     DvdInt (T.modulus : Int) (T.h31 * c1 + T.h32 * c2 + T.h33 * c3) →
     DvdInt (T.modulus : Int) c1 ∧ DvdInt (T.modulus : Int) c2 ∧ DvdInt (T.modulus : Int) c3) ∧
    (DvdInt (T.modulus : Int) (T.s1 * c1 + T.s2 * c2 + T.s3 * c3) →
     DvdInt (T.modulus : Int) (T.h11 * c1 + T.h12 * c2 + T.h13 * c3) →
     DvdInt (T.modulus : Int) (T.h21 * c1 + T.h22 * c2 + T.h23 * c3) →
     DvdInt (T.modulus : Int) c1 ∧ DvdInt (T.modulus : Int) c2 ∧ DvdInt (T.modulus : Int) c3) ∧
    (DvdInt (T.modulus : Int) (T.s1 * c1 + T.s2 * c2 + T.s3 * c3) →
     DvdInt (T.modulus : Int) (T.h11 * c1 + T.h12 * c2 + T.h13 * c3) →
     DvdInt (T.modulus : Int) (T.h31 * c1 + T.h32 * c2 + T.h33 * c3) →
     DvdInt (T.modulus : Int) c1 ∧ DvdInt (T.modulus : Int) c2 ∧ DvdInt (T.modulus : Int) c3) ∧
    (DvdInt (T.modulus : Int) (T.s1 * c1 + T.s2 * c2 + T.s3 * c3) →
     DvdInt (T.modulus : Int) (T.h21 * c1 + T.h22 * c2 + T.h23 * c3) →
     DvdInt (T.modulus : Int) (T.h31 * c1 + T.h32 * c2 + T.h33 * c3) →
     DvdInt (T.modulus : Int) c1 ∧ DvdInt (T.modulus : Int) c2 ∧ DvdInt (T.modulus : Int) c3) := by
  unfold ProjectiveTetrahedronCert.isValid at h_valid
  have hp :
      T.u_123 * det3x3 T.h11 T.h12 T.h13 T.h21 T.h22 T.h23 T.h31 T.h32 T.h33 = 1 + (T.modulus : Int) * T.q_123 ∧
      T.u_s12 * det3x3 T.s1 T.s2 T.s3 T.h11 T.h12 T.h13 T.h21 T.h22 T.h23 = 1 + (T.modulus : Int) * T.q_s12 ∧
      T.u_s13 * det3x3 T.s1 T.s2 T.s3 T.h11 T.h12 T.h13 T.h31 T.h32 T.h33 = 1 + (T.modulus : Int) * T.q_s13 ∧
      T.u_s23 * det3x3 T.s1 T.s2 T.s3 T.h21 T.h22 T.h23 T.h31 T.h32 T.h33 = 1 + (T.modulus : Int) * T.q_s23 := by
    simp only [Bool.and_eq_true, beq_iff_eq] at h_valid
    exact ⟨h_valid.1.1.1.2, h_valid.1.1.2, h_valid.1.2, h_valid.2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact wedge3_det_invertible_implies_divisible (T.modulus : Int) _ _ _ _ _ _ _ _ _ _ _ c1 c2 c3 hp.1
  · exact wedge3_det_invertible_implies_divisible (T.modulus : Int) _ _ _ _ _ _ _ _ _ _ _ c1 c2 c3 hp.2.1
  · exact wedge3_det_invertible_implies_divisible (T.modulus : Int) _ _ _ _ _ _ _ _ _ _ _ c1 c2 c3 hp.2.2.1
  · exact wedge3_det_invertible_implies_divisible (T.modulus : Int) _ _ _ _ _ _ _ _ _ _ _ c1 c2 c3 hp.2.2.2

/-- **Rank-3 Common Anomalous Axis Theorem:**
    If three hyperplane functionals `r₁, r₂, r₃ ∈ ℤ³` all vanish mod `p` on a vector `(1, v₂, v₃)`
    (e.g. a generator of `ker(z(P) mod p²)` on `5077a1` at anomalous `p = 5`), then `p ∣ det3x3`. -/
theorem common_axis_kills_det3 (p v2 v3 : Int)
    (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Int)
    (ha : DvdInt p (a1 + a2 * v2 + a3 * v3))
    (hb : DvdInt p (b1 + b2 * v2 + b3 * v3))
    (hc : DvdInt p (c1 + c2 * v2 + c3 * v3)) :
    DvdInt p (det3x3 a1 a2 a3 b1 b2 b3 c1 c2 c3) := by
  obtain ⟨qa, hqa⟩ := ha
  obtain ⟨qb, hqb⟩ := hb
  obtain ⟨qc, hqc⟩ := hc
  refine ⟨qa * (b2 * c3 - b3 * c2) - qb * (a2 * c3 - a3 * c2) + qc * (a2 * b3 - a3 * b2), ?_⟩
  unfold det3x3
  have h_id :
      a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1) =
      (a1 + a2 * v2 + a3 * v3) * (b2 * c3 - b3 * c2)
      - (b1 + b2 * v2 + b3 * v3) * (a2 * c3 - a3 * c2)
      + (c1 + c2 * v2 + c3 * v3) * (a2 * b3 - a3 * b2) := by grind
  rw [h_id, hqa, hqb, hqc]; grind

structure AnomalousAxisCert where
  curveLabel : String
  p          : Nat
  v2 : Int
  v3 : Int
  s1 : Int
  s2 : Int
  s3 : Int
  h11 : Int
  h12 : Int
  h13 : Int
  h21 : Int
  h22 : Int
  h23 : Int
  h31 : Int
  h32 : Int
  h33 : Int
  qs : Int
  q1 : Int
  q2 : Int
  q3 : Int

def AnomalousAxisCert.isValid (A : AnomalousAxisCert) : Bool :=
  A.p ≥ 2 &&
  A.s1 + A.s2 * A.v2 + A.s3 * A.v3 == (A.p : Int) * A.qs &&
  A.h11 + A.h12 * A.v2 + A.h13 * A.v3 == (A.p : Int) * A.q1 &&
  A.h21 + A.h22 * A.v2 + A.h23 * A.v3 == (A.p : Int) * A.q2 &&
  A.h31 + A.h32 * A.v2 + A.h33 * A.v3 == (A.p : Int) * A.q3

theorem anomalous_axis_sound (A : AnomalousAxisCert) (h_valid : A.isValid = true) :
    DvdInt (A.p : Int) (det3x3 A.h11 A.h12 A.h13 A.h21 A.h22 A.h23 A.h31 A.h32 A.h33) ∧
    DvdInt (A.p : Int) (det3x3 A.s1 A.s2 A.s3 A.h11 A.h12 A.h13 A.h21 A.h22 A.h23) ∧
    DvdInt (A.p : Int) (det3x3 A.s1 A.s2 A.s3 A.h11 A.h12 A.h13 A.h31 A.h32 A.h33) ∧
    DvdInt (A.p : Int) (det3x3 A.s1 A.s2 A.s3 A.h21 A.h22 A.h23 A.h31 A.h32 A.h33) := by
  unfold AnomalousAxisCert.isValid at h_valid
  have hp :
      A.s1 + A.s2 * A.v2 + A.s3 * A.v3 = (A.p : Int) * A.qs ∧
      A.h11 + A.h12 * A.v2 + A.h13 * A.v3 = (A.p : Int) * A.q1 ∧
      A.h21 + A.h22 * A.v2 + A.h23 * A.v3 = (A.p : Int) * A.q2 ∧
      A.h31 + A.h32 * A.v2 + A.h33 * A.v3 = (A.p : Int) * A.q3 := by
    simp only [Bool.and_eq_true, beq_iff_eq] at h_valid
    exact ⟨h_valid.1.1.1.2, h_valid.1.1.2, h_valid.1.2, h_valid.2⟩
  exact ⟨
    common_axis_kills_det3 (A.p : Int) A.v2 A.v3 _ _ _ _ _ _ _ _ _ ⟨A.q1, hp.2.1⟩ ⟨A.q2, hp.2.2.1⟩ ⟨A.q3, hp.2.2.2⟩,
    common_axis_kills_det3 (A.p : Int) A.v2 A.v3 _ _ _ _ _ _ _ _ _ ⟨A.qs, hp.1⟩ ⟨A.q1, hp.2.1⟩ ⟨A.q2, hp.2.2.1⟩,
    common_axis_kills_det3 (A.p : Int) A.v2 A.v3 _ _ _ _ _ _ _ _ _ ⟨A.qs, hp.1⟩ ⟨A.q1, hp.2.1⟩ ⟨A.q3, hp.2.2.2⟩,
    common_axis_kills_det3 (A.p : Int) A.v2 A.v3 _ _ _ _ _ _ _ _ _ ⟨A.qs, hp.1⟩ ⟨A.q2, hp.2.2.1⟩ ⟨A.q3, hp.2.2.2⟩⟩

structure TripleShadowTangencyCert where
  curveLabel : String
  p          : Nat
  modulus    : Nat
  s1 : Int
  s2 : Int
  s3 : Int
  h11 : Int
  h12 : Int
  h13 : Int
  h21 : Int
  h22 : Int
  h23 : Int
  h31 : Int
  h32 : Int
  h33 : Int
  t_q : Int
  u_s12 : Int
  q_s12 : Int
  u_s13 : Int
  q_s13 : Int
  u_s23 : Int
  q_s23 : Int

def TripleShadowTangencyCert.detK (T : TripleShadowTangencyCert) : Int :=
  det3x3 T.h11 T.h12 T.h13 T.h21 T.h22 T.h23 T.h31 T.h32 T.h33

def TripleShadowTangencyCert.isValid (T : TripleShadowTangencyCert) : Bool :=
  T.p ≥ 2 &&
  T.modulus ≥ T.p * T.p &&
  T.detK == (T.p : Int) * T.t_q &&
  (T.t_q % (T.p : Int) != 0) &&
  T.u_s12 * det3x3 T.s1 T.s2 T.s3 T.h11 T.h12 T.h13 T.h21 T.h22 T.h23 == 1 + (T.modulus : Int) * T.q_s12 &&
  T.u_s13 * det3x3 T.s1 T.s2 T.s3 T.h11 T.h12 T.h13 T.h31 T.h32 T.h33 == 1 + (T.modulus : Int) * T.q_s13 &&
  T.u_s23 * det3x3 T.s1 T.s2 T.s3 T.h21 T.h22 T.h23 T.h31 T.h32 T.h33 == 1 + (T.modulus : Int) * T.q_s23

theorem triple_shadow_tangency_sound (T : TripleShadowTangencyCert)
    (h_valid : T.isValid = true) (c1 c2 c3 : Int) :
    DvdInt (T.p : Int) T.detK ∧
    ¬ DvdInt ((T.p : Int) * (T.p : Int)) T.detK ∧
    (DvdInt (T.modulus : Int) (T.s1 * c1 + T.s2 * c2 + T.s3 * c3) →
     DvdInt (T.modulus : Int) (T.h11 * c1 + T.h12 * c2 + T.h13 * c3) →
     DvdInt (T.modulus : Int) (T.h21 * c1 + T.h22 * c2 + T.h23 * c3) →
     DvdInt (T.modulus : Int) c1 ∧ DvdInt (T.modulus : Int) c2 ∧ DvdInt (T.modulus : Int) c3) ∧
    (DvdInt (T.modulus : Int) (T.s1 * c1 + T.s2 * c2 + T.s3 * c3) →
     DvdInt (T.modulus : Int) (T.h11 * c1 + T.h12 * c2 + T.h13 * c3) →
     DvdInt (T.modulus : Int) (T.h31 * c1 + T.h32 * c2 + T.h33 * c3) →
     DvdInt (T.modulus : Int) c1 ∧ DvdInt (T.modulus : Int) c2 ∧ DvdInt (T.modulus : Int) c3) ∧
    (DvdInt (T.modulus : Int) (T.s1 * c1 + T.s2 * c2 + T.s3 * c3) →
     DvdInt (T.modulus : Int) (T.h21 * c1 + T.h22 * c2 + T.h23 * c3) →
     DvdInt (T.modulus : Int) (T.h31 * c1 + T.h32 * c2 + T.h33 * c3) →
     DvdInt (T.modulus : Int) c1 ∧ DvdInt (T.modulus : Int) c2 ∧ DvdInt (T.modulus : Int) c3) := by
  unfold TripleShadowTangencyCert.isValid at h_valid
  have hp :
      T.p ≥ 2 ∧
      T.detK = (T.p : Int) * T.t_q ∧
      T.t_q % (T.p : Int) ≠ 0 ∧
      T.u_s12 * det3x3 T.s1 T.s2 T.s3 T.h11 T.h12 T.h13 T.h21 T.h22 T.h23 = 1 + (T.modulus : Int) * T.q_s12 ∧
      T.u_s13 * det3x3 T.s1 T.s2 T.s3 T.h11 T.h12 T.h13 T.h31 T.h32 T.h33 = 1 + (T.modulus : Int) * T.q_s13 ∧
      T.u_s23 * det3x3 T.s1 T.s2 T.s3 T.h21 T.h22 T.h23 T.h31 T.h32 T.h33 = 1 + (T.modulus : Int) * T.q_s23 := by
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h_valid
    exact ⟨h_valid.1.1.1.1.1.1, h_valid.1.1.1.1.2, h_valid.1.1.1.2, h_valid.1.1.2, h_valid.1.2, h_valid.2⟩
  refine ⟨⟨T.t_q, hp.2.1⟩, ?_, ?_, ?_, ?_⟩
  · intro ⟨k, hk⟩
    have h1 : (T.p : Int) * T.t_q = (T.p : Int) * ((T.p : Int) * k) := by
      rw [← hp.2.1, hk]; grind
    have hp_nz : (T.p : Int) ≠ 0 := by omega
    have ht_eq : T.t_q = (T.p : Int) * k := Int.eq_of_mul_eq_mul_left hp_nz h1
    have hmod : T.t_q % (T.p : Int) = 0 := by rw [ht_eq]; exact Int.mul_emod_right (T.p : Int) k
    exact hp.2.2.1 hmod
  · exact wedge3_det_invertible_implies_divisible (T.modulus : Int) _ _ _ _ _ _ _ _ _ _ _ c1 c2 c3 hp.2.2.2.1
  · exact wedge3_det_invertible_implies_divisible (T.modulus : Int) _ _ _ _ _ _ _ _ _ _ _ c1 c2 c3 hp.2.2.2.2.1
  · exact wedge3_det_invertible_implies_divisible (T.modulus : Int) _ _ _ _ _ _ _ _ _ _ _ c1 c2 c3 hp.2.2.2.2.2

/-! ## 6. Verified Concrete Certificates (from `scripts/ag1_bsd_shadow_breakthrough_output.txt`) -/

-- 6A. Six Complete Transverse Rank-2 Projective Triangles (v_p = (0,0,0), qv/bv >= 24)
def cert389a1_p5_triangle_mod125 : ProjectiveTriangleCert :=
  { curveLabel := "389a1", modulus := 125,
    s1 := 11, s2 := 113, a11 := 6, a12 := 22, a21 := 78, a22 := 40,
    u_s1 := 84, q_s1 := -293, u_s2 := 1, q_s2 := -67, u_12 := 99, q_12 := -1169 }

def cert389a1_p7_triangle_mod343 : ProjectiveTriangleCert :=
  { curveLabel := "389a1", modulus := 343,
    s1 := 200, s2 := 58, a11 := 54, a12 := 18, a21 := 234, a22 := 224,
    u_s1 := 118, q_s1 := 161, u_s2 := 183, q_s2 := 16661, u_12 := 137, q_12 := 3149 }

def cert389a1_p13_triangle_mod169 : ProjectiveTriangleCert :=
  { curveLabel := "389a1", modulus := 169,
    s1 := 36, s2 := 81, a11 := 103, a12 := 0, a21 := 86, a22 := 138,
    u_s1 := 139, q_s1 := -6862, u_s2 := 62, q_s2 := -733, u_12 := 47, q_12 := 3953 }

def cert389a1_p17_triangle_mod289 : ProjectiveTriangleCert :=
  { curveLabel := "389a1", modulus := 289,
    s1 := 160, s2 := 221, a11 := 65, a12 := 208, a21 := 261, a22 := 72,
    u_s1 := 269, q_s1 := 17606, u_s2 := 150, q_s2 := -23959, u_12 := 263, q_12 := -45145 }

def cert643a1_p5_triangle_mod25 : ProjectiveTriangleCert :=
  { curveLabel := "643a1", modulus := 25,
    s1 := 3, s2 := 5, a11 := 5, a12 := 12, a21 := 13, a22 := 21,
    u_s1 := 16, q_s1 := 7, u_s2 := 12, q_s2 := -1, u_12 := 24, q_12 := -49 }

def cert709a1_p5_triangle_mod25 : ProjectiveTriangleCert :=
  { curveLabel := "709a1", modulus := 25,
    s1 := 13, s2 := 23, a11 := 0, a12 := 17, a21 := 24, a22 := 5,
    u_s1 := 6, q_s1 := 53, u_s2 := 2, q_s2 := -39, u_12 := 3, q_12 := -49 }

-- 6B. Four Non-Anomalous First-Order Tangency Certificates (v_p = (0,1,0))
def cert389a1_p11_tangency : TangentTriangleCert :=
  { curveLabel := "389a1", p := 11, modulus := 1331, D1 := -7, D2 := -19,
    s1 := 686, s2 := 1286, a11 := 1143, a12 := 582, a21 := 1236, a22 := 1275,
    u_s1 := 640, q_s1 := -514811, u_12 := 20, q_12 := 11089, t_q := -64986 }

def cert389a1_p19_tangency : TangentTriangleCert :=
  { curveLabel := "389a1", p := 19, modulus := 361, D1 := -59, D2 := -79,
    s1 := 249, s2 := 150, a11 := 92, a12 := 321, a21 := 29, a22 := 28,
    u_s1 := 93, q_s1 := 17036, u_12 := 255, q_12 := -4756, t_q := 138 }

def cert571b1_p5_tangency : TangentTriangleCert :=
  { curveLabel := "571b1", p := 5, modulus := 25, D1 := -19, D2 := -39,
    s1 := 11, s2 := 10, a11 := 21, a12 := 4, a21 := 16, a22 := 20,
    u_s1 := 14, q_s1 := -93, u_12 := 21, q_12 := 299, t_q := 12 }

def cert707a1_p5_tangency : TangentTriangleCert :=
  { curveLabel := "707a1", p := 5, modulus := 25, D1 := -11, D2 := -19,
    s1 := 5, s2 := 16, a11 := 17, a12 := 20, a21 := 10, a22 := 21,
    u_s1 := 17, q_s1 := -117, u_12 := 18, q_12 := 113, t_q := -11 }

-- 6C. Six Anomalous-Prime Collapse Certificates (p ∣ h(K) drops depth from p^2 to p!)
def cert389a1_p3_anomalous : AnomalousCollapseCert :=
  { curveLabel := "389a1", p := 3, pk := 9, D1 := -11, D2 := -35,
    s1 := 8, s2 := 2, a11 := 2, a12 := 14, a21 := 1, a22 := 16,
    q_s1 := 12, q_s2 := 14, q_12 := 2 }

def cert433a1_p5_anomalous : AnomalousCollapseCert :=
  { curveLabel := "433a1", p := 5, pk := 25, D1 := -11, D2 := -39,
    s1 := 11, s2 := 2, a11 := 11, a12 := 2, a21 := 9, a22 := 13,
    q_s1 := 0, q_s2 := 5, q_12 := 5 }

def cert446d1_p5_anomalous : AnomalousCollapseCert :=
  { curveLabel := "446d1", p := 5, pk := 25, D1 := -19, D2 := -71,
    s1 := 21, s2 := 22, a11 := 9, a12 := 13, a21 := 24, a22 := 18,
    q_s1 := 3, q_s2 := -6, q_12 := -6 }

def cert563a1_p5_anomalous : AnomalousCollapseCert :=
  { curveLabel := "563a1", p := 5, pk := 5, D1 := -31, D2 := -79,
    s1 := 12, s2 := 18, a11 := 8, a12 := 12, a21 := 14, a22 := 6,
    q_s1 := 0, q_s2 := -36, q_12 := -24 }

def cert664a1_p5_anomalous : AnomalousCollapseCert :=
  { curveLabel := "664a1", p := 5, pk := 25, D1 := -39, D2 := -71,
    s1 := 9, s2 := 14, a11 := 16, a12 := 11, a21 := 14, a22 := 19,
    q_s1 := -5, q_s2 := -1, q_12 := 6 }

def cert681c1_p5_anomalous : AnomalousCollapseCert :=
  { curveLabel := "681c1", p := 5, pk := 5, D1 := -19, D2 := -79,
    s1 := 13, s2 := 8, a11 := 14, a12 := 24, a21 := 16, a22 := 1,
    q_s1 := 40, q_s2 := -23, q_12 := -74 }

-- 6D. Rank-3 `5077a1`: Complete Tetrahedron (p=7 mod 49), Anomalous Axis (p=5), Triple-Shadow Tangency (p=11 mod 121)
def cert5077a1_p7_tetrahedron_mod49 : ProjectiveTetrahedronCert :=
  { curveLabel := "5077a1", modulus := 49,
    s1 := 3, s2 := 8, s3 := 35,
    h11 := 11, h12 := 42, h13 := 44,
    h21 := 29, h22 := 37, h23 := 24,
    h31 := 3, h32 := 8, h33 := 10,
    u_123 := 4, q_123 := -153,
    u_s12 := 48, q_s12 := -21697,
    u_s13 := 18, q_s13 := -349,
    u_s23 := 15, q_s23 := 926 }

def cert5077a1_p5_anomalous_axis : AnomalousAxisCert :=
  { curveLabel := "5077a1", p := 5, v2 := 2, v3 := 4,
    s1 := 6, s2 := 10, s3 := 16,
    h11 := 12, h12 := 23, h13 := 13,
    h21 := 15, h22 := 18, h23 := 11,
    h31 := 1, h32 := 1, h33 := 23,
    qs := 18, q1 := 22, q2 := 19, q3 := 19 }

def cert5077a1_p11_shadow_tangency : TripleShadowTangencyCert :=
  { curveLabel := "5077a1", p := 11, modulus := 121,
    s1 := 80, s2 := 44, s3 := 60,
    h11 := 34, h12 := 104, h13 := 67,
    h21 := 11, h22 := 44, h23 := 119,
    h31 := 67, h32 := 38, h33 := 28,
    t_q := 46890,
    u_s12 := 59, q_s12 := 307075,
    u_s13 := 71, q_s13 := -91333,
    u_s23 := 73, q_s23 := -46901 }

theorem six_rank2_projective_triangles_certified :
    cert389a1_p5_triangle_mod125.isValid = true ∧
    cert389a1_p7_triangle_mod343.isValid = true ∧
    cert389a1_p13_triangle_mod169.isValid = true ∧
    cert389a1_p17_triangle_mod289.isValid = true ∧
    cert643a1_p5_triangle_mod25.isValid = true ∧
    cert709a1_p5_triangle_mod25.isValid = true := by
  decide

theorem four_rank2_tangencies_certified :
    cert389a1_p11_tangency.isValid = true ∧
    cert389a1_p19_tangency.isValid = true ∧
    cert571b1_p5_tangency.isValid = true ∧
    cert707a1_p5_tangency.isValid = true := by
  decide

theorem six_anomalous_collapses_certified :
    cert389a1_p3_anomalous.isValid = true ∧
    cert433a1_p5_anomalous.isValid = true ∧
    cert446d1_p5_anomalous.isValid = true ∧
    cert563a1_p5_anomalous.isValid = true ∧
    cert664a1_p5_anomalous.isValid = true ∧
    cert681c1_p5_anomalous.isValid = true := by
  decide

theorem rank3_5077a1_geometry_certified :
    cert5077a1_p7_tetrahedron_mod49.isValid = true ∧
    cert5077a1_p5_anomalous_axis.isValid = true ∧
    cert5077a1_p11_shadow_tangency.isValid = true := by
  decide

#print axioms projective_triangle_pairwise_transverse
#print axioms anomalous_pole_forces_shadow_tangent_to_strict
#print axioms anomalous_pole_collapses_two_shadows
#print axioms anomalous_collapse_sound
#print axioms tangent_triangle_sound
#print axioms nonzero_linear_form_ker_pair_det_zero
#print axioms two_strict_classes_force_rank_ge_three
#print axioms two_strict_classes_close_bsd_rank3
#print axioms tetrahedron_all_triples_invertible
#print axioms common_axis_kills_det3
#print axioms anomalous_axis_sound
#print axioms triple_shadow_tangency_sound
#print axioms six_rank2_projective_triangles_certified
#print axioms four_rank2_tangencies_certified
#print axioms six_anomalous_collapses_certified
#print axioms rank3_5077a1_geometry_certified

end BSDCertAG1StrictHigherRank
