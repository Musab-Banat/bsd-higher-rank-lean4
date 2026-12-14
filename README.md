# BSD Higher-Rank Pinch, Non-CM Atlas & Exterior-Power Laboratory (`v5.0.0`, `Lean 4.36.0`)

**Author:** Mus'ab Banat (Independent Researcher · ORCID: [`0000-0001-9132-3849`](https://orcid.org/0000-0001-9132-3849) · `mossab748@gmail.com`) · **License:** [CC-BY-4.0](LICENSE) · **Prior Lean 4 Methodology:** [`ns-comoving-leray-lean4`](https://doi.org/10.5281/zenodo.25050648) (`DOI: 10.5281/zenodo.25050648`)

A unified, machine-checked `Lean 4.36.0` (zero Mathlib, strict 4-Tier TCB) and `C++17`/`PARI/GP`/`Python`/`SageMath` laboratory investigating the **Birch and Swinnerton-Dyer (BSD) Conjecture** across analytic ranks $r = 2, 3, 4, 5$, uniting structural Iwasawa pinches and Weierstrass CAP (`BSDRank2`) with deep non-CM `389a1` (`p < 50,000`, `p₂ = 32,667,367`, `P₁₉^Kol`) and an 8-curve prime-conductor atlas (`BSD2`).

- **Formal Verification (`lean_formalization/`):** **35 `Lean 4` files** across `BSDRank2`, `BSD2`, `Audit.lean` (`68` audited declarations: standard Lean axioms `propext`, `Classical.choice`, `Quot.sound` only in Tiers 1–2; zero `sorryAx` / `Lean.ofReduceBool`), `Main.lean` (`lake exe bsdrank2`, Stages `[1]`–`[18]`), and isolated `OpenConjecture.lean` (sole `sorry`: `BSD2.sha389_finite`).
- **Computational Verification (`src/cpp/`, `src/gp/`, `src/python/`, `src/sage/`):** Complete `p < 50,000` (`5,133` primes) + `28` supersingular (`< 100k`) + `195` anomalous (`<= 62M`) + `p₂ = 32,667,367` scans on `389a1`, `8`-curve prime-conductor $\mathbb{P}^1(\mathbb{F}_N)$ provenance & 1-pass overconvergent `ps_general` (`9/11` degenerate ordinary regulators `< 100k` settled incl. double zero `709a1@7`), Rank-2 non-trivial `#Ш[2] = 4` audit, Sturm visibility, 72-curve multi-rank sweep up to Rank-5 (`19047851a1`), and **Phase III–VI** Weierstrass-derived Hecke & `E(F_ℓ)` CAP (`50` Rank-2 + `20` Rank-3).
- **Manuscripts (`paper/`):** Main `v5.0.0` unified monograph [`bsd_higher_rank_pinch.pdf`](paper/bsd_higher_rank_pinch.pdf), *Math. Comp.* computational non-CM paper [`math_comp_noncm_bsd.pdf`](paper/math_comp_noncm_bsd.pdf), and *CPP/JAR* Lean 4 kernel paper [`cpp_lean4_bsd_kernel.pdf`](paper/cpp_lean4_bsd_kernel.pdf).
- **Interactive UI (`web/`):** Self-contained unified RTL explorer [`bsd_unified_explorer.html`](web/bsd_unified_explorer.html) and Phase V explorer [`bsd_multirank_explorer.html`](web/bsd_multirank_explorer.html).

---

## One-Command End-to-End Verification

```bash
make verify-fast   # or ./verify_all.sh (CI-ready)
```

This script verifies GP/Python/C++ self-tests & $\mathbb{P}^1(\mathbb{F}_N)$ provenances, builds & audits `BSD2` + `BSDRank2` + `Audit.lean` + `OpenConjecture.lean` + `lake exe bsdrank2`, compiles all three LaTeX PDFs, and checks `MANIFEST.sha256`. Extended sweeps live in `scripts/verify_full.sh`.

---

## Repository Structure

### 1. `Lean 4` Formalization (`lean_formalization/`)
Entrypoints: `BSDRank2.lean`, `BSD2.lean`, `Audit.lean` (`68` `#print axioms` checks), `OpenConjecture.lean` (isolated Tier-4 `sorry`), and `Main.lean` (`bsdrank2` Stages `[1]`–`[18]`).

| Module (`BSDRank2/*.lean`) | Key Formalized Theorems & Certificates |
| :--- | :--- |
| `IwasawaStructure.lean` | `rank2_pinch_forces_semisimple_and_exact_corank` (eliminates Jordan blocks at $T=0$) |
| `PadicValuationPinch.lean` | `kato_unit_ratio_kills_sha`, `exact_finite_sha_order_from_padic_excess`, `supersingular_dcris_unit_kills_sha` |
| `KolyvaginKimDescent.lean` | `kim_rank2_sha_trivial_iff_descent`, `kim_coboundary_obstruction_vanishes`, `finite_field_local_global_sha_certificate` (`0` axioms) |
| `WedgeIndependence.lean` | `wedge_det_invertible_implies_divisible`, `LocalWedgeCert` ($2 \times 2$ exterior square $\bigwedge^2$) |
| `ShadowLines.lean` | `shadow_basis_reconstruction`, `shadow_lines_transverse`, `shadow_lines_integral_direct_sum_mod` |
| `CensusCertificates.lean` | `all_12_rank2_curves_wedge_certified`, `curve_389a1_shadow_lines_certified`, `all_6_rank3_curves_wedge_certified`, `all_3_rank2_nontrivial_sha4_certified` |
| `MasterTheorem.lean` | `complete_bsd_rank2_resolution_from_two_bridges`, `biquadratic_shadow_pins_both_directions` |
| `BridgeReduction.lean` | `analytic_rank2_forces_padic_order_ge_two`, `banwait_kato_su_cyclotomic_criterion`, `no_go_iwasawa_alone_cannot_close_bridge_II` |
| `StrictSelmerOneClassPinch.lean` | `injective_hom_preserves_nontorsion` (`0` axioms), `single_strict_motivic_class_closes_bsd_rank2`, `curve_389a1_projective_triangle_certified` |
| `Rank3Generalization.lean` | `general_rank_pinch_forces_semisimple`, `cramer3x3_elimination_identity`, `wedge3_det_invertible_implies_divisible`, `complete_bsd_rank3_resolution` |
| `Rank4Generalization.lean` | `cramer4x4_elimination_identity`, `wedge4_det_invertible_implies_divisible`, `complete_bsd_rank4_resolution`, `curve_234446a1_rank4_wedge_certified` |
| `ExplicitReciprocityBridge.lean` | `bdp_castella_stark_chain_closes_bsd_rank2` (`BDP -> Castella 2022 -> 1D Elliptic Stark`) |
| `CasselsTatePairing.lean` | `symplectic_sha_valuation_even`, `skew3x3_det_eq_zero`, `skew4x4_det_eq_pfaffian_sq` (Cayley's $4 \times 4$ Pfaffian theorem) |
| `VisibilityTheory.lean` | `visibility_forces_nontrivial_sha_dim`, `cremona_mazur_visibility_congruences_certified` (Sturm bounds $95$ and $152$) |
| `ArbitraryRankGeneralization.lean` | `matrix_bezout_implies_all_divisible` ($U \cdot M = I_r + p \cdot Q$ for arbitrary $r \in \mathbb{N}$), `complete_bsd_arbitrary_rank_resolution`, `curve_19047851a1_rank5_wedge_certified` |
| `HeightPositivity.lean` | `upperTri_exact_solve`, `precond_height_pos_def`, `valid_height_cert_implies_pos_def` (arbitrary-rank Néron–Tate $\mathrm{Reg} > 0$) |
| `AnalyticLFunctionCAP.lean` | `divCount_sq_le_four_mul` ($d(n)^2 \le 4n$), `hasse_weil_div_bound_implies_linear`, `cert_pi_bracket_consistent`, `valid_lavrik_cert_implies_nonzero` |
| `ExplicitBDPWitness.lean` | `heegner_389a1_kronecker_splits`, `valid_mtt_cert_closes_bridge_I`, `valid_waldspurger_cert_nonzero`, `certified_389a1_heegner_splits_kernel`, `consistency_389a1_schema_satisfiable` |
| `AnalyticCAPCertificates.lean` | Kernel-certified (`by decide`) 7-curve `HeightPosCert` & `LavrikTailCert` ($M \le 2800$), `certMTT_389a1_valid` ($q=625$), `certified_389a1_analytic_cap_kernel`, `certified_389a1_complete_bsd_cap_conditional`, `consistency_389a1_complete_bsd_cap_schema` |
| `ExactQuadratureCAP.lean` | `peano_trapezoid_panel_identity`, `composite_trapezoid_refinement_bound`, `valid_lavrik_cert_uniform_cauchy_nonzero`, table-free 48-panel `cert389a1_direct_quadrature_positive` |
| `PadicRegulatorCAP.lean` | `scaled_matrix_bezout_mod_divisible`, `scaled_matrix_bezout_kernel_trivial`, `valid_padic_reg_cert_implies_nonsingular` (arbitrary-rank $\mathrm{Reg}_p \neq 0$) |
| `AnalyticCAP50Census.lean` | Kernel-certified **50/50** Rank-2 `HeightPosCert` + `PadicRegulatorCert` + `LavrikTailCert` (`389a1`..`1534b1`), **7/7** flagship $\mathrm{Reg}_p \neq 0$, **12/12** `MTTPadicLCert(q=625)`, and `#Ш \in \{9,25\}` excess witnesses |
| `WeierstrassHeckeCAP.lean` | `valid_rat_point_satisfies_scaled_weierstrass`, `valid_qr_prime_cert_iff_square_mod`, `qrCerts400_all_valid`, `valid_hecke_prefix_certifies_dirichlet_coeffs`, `valid_weierstrass_wedge_cert_implies_divisible` ($E(\mathbb{F}_\ell)$ group law + Matrix-Bezout) |
| `Rank3QuadratureMTTCAP.lean` | `general_quadrature_specializes_to_389a1`, `cert5077a1_direct_quadrature_gt_170`, `valid_mtt3_cert_closes_rank3_bridge_I`, `certMTT3_5077a1_valid`, `certified_5077a1_complete_bsd_rank3_cap` |
| `Rank3Weierstrass20Census.lean` | **20/20** Rank-3 wedge/height/`Reg_p`/Lavrik/Hecke certificates, **50/50** Rank-2 Weierstrass wedge + Hecke, `high_rank_and_sha4_weierstrass_hecke_wedge_certified` |
| `PrimeConductorAtlasCAP.lean` | Phase VI unification of 8 prime-conductor curves (`N < 1000`), `all_9_settled_degenerate_ordinary_regs_certified` (`PadicRegulatorCert` incl. double zero `double_zero_709a1_p7_nonsingular`), `all_11_exceptional_atlas_entries_consistent`, `phase_vi_atlas_and_deep_389a1_kernel_certified` |
| `BSD2/{CertsBase,CertsMid,Certs,Core}.lean` | Deep non-CM `389a1` (`48859..50000`, `28` supersingular `<100k`, `p₁=16231`, `p₂=32667367`, `P₁₉^Kol` mod `809`), `709a1@(5,7)`, explicit §6b parameter bridges & §7 consistency/independence (`section6_axioms_independent_of_shaFinite`) |

### 2. Computational Engines (`src/cpp/`, `src/gp/`, `src/python/`, `src/sage/`)
- `src/cpp/{ordinary_50k,supersing_all,ps_16231,ps_general,harvey_e2_and_anomalous,hunt_sibling}.cpp`: AVX2/scalar symmetry-folded Manin symbol evaluators, 1-pass leaf-peeled Pollack--Stevens overconvergent mod-$p^2$ solvers, $O(p/12)$ Katz--Serre--Ramanujan $e_2 \bmod p$ solver, and $O(\log p)$ division-polynomial scanner ($\le 62\mathrm{M}$).
- `src/gp/export_and_verify_inputs.gp`: Deterministic $\mathbb{P}^1(\mathbb{F}_N)$ export and Manin/$T_2$ audit across all 8 prime-conductor curves (`err2=err3=erri=errT2=0`), matching `data/p1_*.txt` byte-for-byte.
- `src/gp/{audit_and_pinch,heegner_tower_collapse,shadow_lines_and_census,regulator_sweep_389a1,projective_triangle_389a1,nontrivial_sha_and_rank3,rank3_and_rank4_census,large_scale_multirank_census}.gp`: Phase I--II Iwasawa pinch, shadow lines (`mod 125`), projective triangle, $\#\Sha = 4$ / visibility, and 72-curve multi-rank sweeps.
- `src/gp/{bsd_analytic_cap,generate_analytic_cap_lean,generate_50curve_cap_lean,generate_v4_rank3_weierstrass_cap}.gp`: Deterministic emitters for Lean kernel CAP certificates (`AnalyticCAPCertificates`, `AnalyticCAP50Census`, `Rank3Weierstrass20Census`).
- `src/gp/{rank2_atlas_100k,anomalous_62M,verify_32667367,kolyvagin_point_d7_p5,kurihara,higher_gz_twist7}.gp`: Deep non-CM `389a1` ($< 62\mathrm{M}$), $p_2 = 32{,}667{,}367$, quintic $P_{19}^{\mathrm{Kol}}$, and 8-curve $< 100\mathrm{k}$ atlas verification scripts.
- `src/python/{crosscheck_independent,bsd_rank2_engine,selmer_descent_model}.py` & `src/sage/crosscheck_sagemath.py`: Independent pure-Python BigInt Manin + formal-group + $P_{19}^{\mathrm{Kol}}$ verifier, derived-Heegner descent models, and SageMath referee cross-checks.
