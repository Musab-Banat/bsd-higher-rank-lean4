import BSDRank2
import BSD2

/-!
# Unified 4-Tier TCB Axiom Audit (`BSDRank2` + `BSD2`)

Zero-TCB verification script printing the exact axiom footprint across BOTH packages:
  - Tier 1 & Tier 2 (`BSDRank2.*`, `BSD2Certs.*`, `BSD2.*` §0–§6a & §7): strict pure
    Lean `4.36.0` kernel proofs (`propext`, `Classical.choice`, `Quot.sound` only; NEVER `sorryAx`,
    `Lean.ofReduceBool`, or `Lean.trustCompiler`).
  - Tier 3 (`BSD2.*` §6b explicit interface theorems): explicitly declare the
    published theorems & verified C++/GP external inputs (`skinnerUrban`, `katoDiv`,
    `steinWuthrich389`, `ordinary50kSettled389`, etc.), proved jointly satisfiable and
    non-circular in `BSD2.section6_axioms_consistent` and `BSD2.section6_axioms_independent_of_shaFinite`.
  - Tier 4 (`OpenConjecture.lean`): intentionally EXCLUDED here; holds the sole isolated
    `sorry` (`BSD2.sha389_finite : ShaFinite E389`).
-/

-- Tier 1 & 2 certificates (`BSD2Certs`)
#print axioms BSD2Certs.tables_and_manin_T2_certified
#print axioms BSD2Certs.supersing_p107_kernel_certified
#print axioms BSD2Certs.hasse_pins_m_107
#print axioms BSD2Certs.kurihara_p7_kernel_certified
#print axioms BSD2Certs.hasse_pins_m_673
#print axioms BSD2Certs.prime_113
#print axioms BSD2Certs.prime_673

-- Primality & Hasse-window bounds (`BSD2` §0–§5)
#print axioms BSD2.prime_389
#print axioms BSD2.prime_709
#print axioms BSD2.prime_809
#print axioms BSD2.prime_16231
#print axioms BSD2.prime_48869
#print axioms BSD2.prime_49003
#print axioms BSD2.prime_49043
#print axioms BSD2.prime_50021
#print axioms BSD2.prime_32667367
#print axioms BSD2.unique_multiple_in_hasse_window

-- Abstract BSD rank-2 structural theorems (`BSD2` §1–§5)
#print axioms BSD2.shaFin_of_Zero
#print axioms BSD2.shaFin_of_ord
#print axioms BSD2.shaZero_of_padic_bsd
#print axioms BSD2.shaZero_of_kurihara_pair
#print axioms BSD2.heegner_cannot_upper_bound_rank2
#print axioms BSD2.kim_higher_gz_forces_both_sha_zero
#print axioms BSD2.no_finite_mirror_set_uniform
#print axioms BSD2.exterior_square_rank_over_Q_vs_real_quad
#print axioms BSD2.mock_plectic_only_bad_primes
#print axioms BSD2.plecticDet_split_signature_1_1
#print axioms BSD2.plecticDet_rational_rank2_vanishes
#print axioms BSD2.galois_equivariant_wedge_to_rational_zero
#print axioms BSD2.sha_finite_of_rank2_system

-- Arithmetic geometry kernel certificates (`BSD2` §6a)
#print axioms BSD2.kernel_curve389_generators_and_disc
#print axioms BSD2.kernel_reg_small_primes
#print axioms BSD2.kernel_16231_regulator_degeneracy
#print axioms BSD2.hasse_pins_m_16231
#print axioms BSD2.sibling_32667367_regulator_degeneracy
#print axioms BSD2.hasse_pins_m_32667367
#print axioms BSD2.manin_and_hecke_T2_certified
#print axioms BSD2.kurihara_p5_kernel_certified
#print axioms BSD2.l3_kernel_certified
#print axioms BSD2.kernel_reg_48859_48869
#print axioms BSD2.kernel_709a1_simultaneous_degeneracy_5_and_7
#print axioms BSD2.hasse_pins_m_809
#print axioms BSD2.kolyvagin_d7_p5_l19_kernel_certified
#print axioms BSD2.primes_in_48859_50000_complete

-- Phase VI Unified Kernel CAPs (`BSDRank2`)
#print axioms BSDRank2.all_7_prime_conductors_lt1000_prime
#print axioms BSDRank2.prime_conductor_8_census_heights_valid
#print axioms BSDRank2.prime_conductor_8_census_padic_regs_valid
#print axioms BSDRank2.prime_conductor_8_census_lavrik_valid
#print axioms BSDRank2.prime_conductor_8_census_weierstrass_wedge_valid
#print axioms BSDRank2.prime_conductor_8_census_hecke_valid
#print axioms BSDRank2.all_11_settled_degenerate_ordinary_regs_certified
#print axioms BSDRank2.double_zero_709a1_p7_nonsingular
#print axioms BSDRank2.all_11_exceptional_atlas_entries_consistent
#print axioms BSDRank2.phase_vi_atlas_and_deep_389a1_kernel_certified
#print axioms BSDRank2.valid_torsion_cert_implies_no_torsion_and_rank
#print axioms BSDRank2.all_75_unconditional_lower_rank_torsion_free_certified
#print axioms BSDRank2.all_9_prime_conductors_manin_T2_kernel_certified
#print axioms BSDRank2.all_prime_conductor_mtt_chunks_derived_in_kernel
#print axioms BSDRank2.all_75_padic_regulators_from_weierstrass_certified
#print axioms BSDRank2.all_11_atlas_and_5077_katz_degeneracy_certified
#print axioms BSDRank2.regulator_double_zero_vs_genuine_sha_separation
#print axioms BSDRank2.all_kolyvagin_p3_non3divisible_certified
#print axioms BSDRank2.multi_curve_kurihara_ord2_certified
#print axioms BSDRank2.ssComp1_709a1_p61_kernel_vanishes
#print axioms BSDRank2.ssComp2_709a1_p61_kills_sha
#print axioms BSDRank2.all_11_higher_rank_landmarks_certified
#print axioms BSDRank2.phase_vii_higher_rank_and_atlas_certified
#print axioms BSDCertV2.all_certs_count
#print axioms BSDCertV2.all_71_certs_verified
#print axioms TwoIsogenyDescent4.all_obstructions_count
#print axioms TwoIsogenyDescent4.all_28_obstructions_mod16
#print axioms BSDRank2.strong_pbsd_cert_forces_sha_trivial
#print axioms BSDRank2.all_20_higher_rank_degen_regs_certified
#print axioms BSDRank2.all_16_higher_rank_strong_pbsd_certified
#print axioms BSDRank2.double_zero_rank3_24546a1_p5_certified
#print axioms BSDRank2.minimal_rank4_234446a1_strong_pbsd_certified
#print axioms BSDRank2.minimal_rank5_19047851a1_strong_pbsd_certified
#print axioms BSDRank2.phase_viii_strong_pbsd_breakthrough_certified
#print axioms BSDRank2.all_4_birch_fricke_mtt_derived_in_kernel
#print axioms BSDRank2.omega_deconv_kills_linear_term
#print axioms BSDRank2.v7BinomNat_eq_natChoose
#print axioms BSDRank2.choose_prime_pow_dvd_of_lt
#print axioms BSDRank2.choose_prime_pow_at_p_mod_prime_pow
#print axioms BSDRank2.deconv_restores_exact_leading_coeff
#print axioms BSDRank2.deconv_at_p_ambiguous_without_m1
#print axioms BSDRank2.strong_pbsd_double_zero_vs_sha_separation
#print axioms BSDRank2.omega_sep_709a1_p7
#print axioms BSDRank2.omega_sep_24546a1_p5
#print axioms BSDRank2.omega_sep_234446a1_p7
#print axioms BSDRank2.omega_sep_19047851a1_p5
#print axioms BSDRank2.valid_strong_arch_bsd_cert_sound
#print axioms BSDRank2.phase_ix_archimedean_strong_bsd_certified
#print axioms BSDRank2.certified_389a1_analytic_cap_kernel
#print axioms BSDRank2.certified_389a1_complete_bsd_cap_conditional
#print axioms BSDRank2.consistency_389a1_complete_bsd_cap_schema

-- Tier 3 explicit interface bridges & §7 independence audit (`BSD2` §6b & §7)
#print axioms BSD2.sha389_zero_3
#print axioms BSD2.sha389_zero_107
#print axioms BSD2.sha389_zero_kurihara
#print axioms BSD2.sha389_zero_16231
#print axioms BSD2.skinner_urban_implies_p2_divides_c2_Lp
#print axioms BSD2.skinner_urban_p2_leading_if_shaFin
#print axioms BSD2.sha389_zero_all_below_48859
#print axioms BSD2.sha389_zero_all_below_50000
#print axioms BSD2.e389_satisfies_section6
#print axioms BSD2.section6_axioms_consistent
#print axioms BSD2.section6_axioms_independent_of_shaFinite
