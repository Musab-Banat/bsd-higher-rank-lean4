# BSD Higher-Rank Pinch & Exterior-Power Laboratory (`Lean 4.36.0` + `PARI/GP 2.15.4`)

**Author:** Musab Banat (Hashemite University) · **License:** [CC-BY-4.0](LICENSE) · **Prior Lean 4 Methodology:** [`ns-comoving-leray-lean4`](https://doi.org/10.5281/zenodo.25050648) (`DOI: 10.5281/zenodo.25050648`)

A machine-checked formal and computational laboratory investigating the **Birch and Swinnerton-Dyer (BSD) Conjecture** at analytic ranks $r \ge 2$ (tested explicitly across $r = 2, 3, 4, 5$).

- **Formal Verification (`lean_formalization/`):** **25 `Lean 4` modules**, **116 headline theorems & kernel certificates**, **`0 sorry`s**, and **`0` custom axioms**.
- **Computational Verification (`*.gp`, `*.py`):** Exact $p$-adic BSD valuations, 93-prime regulator sweep & projective triangle on `389a1`, Rank-2 non-trivial `#Ш[2] = 4` 2-descent audit (`194040co6`, `194766c4`, `226005g3`), Sturm-bound Cremona–Mazur visibility (`571a1 ≡ 571b1 mod 2`, `681b1 ≡ 681c1 mod 3`), a **72-curve multi-rank sweep** up to minimal Rank-4 (`234446a1`) and minimal Rank-5 (`19047851a1`), **Phase III Analytic CAP** (`HeightPositivity`, Lavrik $L^{(r)}(E,1)/r! \neq 0$, MTT `q=625`), and **Phase IV Full-Scale CAP** (`ExactQuadratureCAP`, arbitrary-rank `PadicRegulatorCAP` $\mathrm{Reg}_p \neq 0$, **50/50** Rank-2 CAP census, **12/12** raw `MTTPadicLCert`, and `#Ш[p^\infty] = p^2` excess certificates), and **Phase V Weierstrass CAP** (`v4.0.0`: Dirichlet coefficients $a_n$ derived in-kernel from Weierstrass point counts + Hecke recurrences, exact $E(\mathbb{Q})$ generator membership, $E(\mathbb{F}_\ell)$ group-law exterior-power reductions, table-free Rank-3 quadrature $L'''(5077a1,1)/3! > 1.70$, Rank-3 MTT `q=625` Bridge-I, and a **20/20** Rank-3 CAP census `5077a1`..`25451a1`).
- **Interactive Dashboard & Monograph:** Standalone visual explorer (`bsd_multirank_explorer.html`) and self-contained `LaTeX` monograph (`paper/bsd_higher_rank_pinch.tex`, `paper/bsd_higher_rank_pinch.pdf`).

---

## One-Command End-to-End Verification

```bash
./verify_all.sh
```

This script audits zero `sorry`s / zero custom axioms, builds and runs the `Lean 4` executable (`lake build && lake exe bsdrank2`), executes the Python and `PARI/GP` computational suites, and compiles `paper/bsd_higher_rank_pinch.pdf`.

---

## Repository Structure

### 1. `Lean 4` Formalization (`lean_formalization/`)
Entrypoint: `BSDRank2.lean` (kernel `#print axioms` audit) and `Main.lean` (`bsdrank2` certificate runner).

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
| `ExplicitBDPWitness.lean` | `heegner_389a1_kronecker_splits`, `valid_mtt_cert_closes_bridge_I`, `valid_waldspurger_cert_nonzero`, `explicit_389a1_bsd_rank2_closed_under_castella_stark` |
| `AnalyticCAPCertificates.lean` | Kernel-certified (`by decide`) 7-curve `HeightPosCert` & `LavrikTailCert` ($M$ up to $2800$), `certMTT_389a1_valid` ($q=625$), `certified_389a1_complete_bsd_cap` |
| `ExactQuadratureCAP.lean` | `peano_trapezoid_panel_identity`, `composite_trapezoid_refinement_bound`, `valid_lavrik_cert_uniform_cauchy_nonzero`, table-free 48-panel `cert389a1_direct_quadrature_positive` |
| `PadicRegulatorCAP.lean` | `scaled_matrix_bezout_mod_divisible`, `scaled_matrix_bezout_kernel_trivial`, `valid_padic_reg_cert_implies_nonsingular` (arbitrary-rank $\mathrm{Reg}_p \neq 0$) |
| `AnalyticCAP50Census.lean` | Kernel-certified **50/50** Rank-2 `HeightPosCert` + `PadicRegulatorCert` + `LavrikTailCert` (`389a1`..`1534b1`), **7/7** flagship $\mathrm{Reg}_p \neq 0$, **12/12** `MTTPadicLCert(q=625)`, and `#Ш \in \{9,25\}` excess witnesses |
| `WeierstrassHeckeCAP.lean` | `valid_rat_point_satisfies_scaled_weierstrass`, `valid_qr_prime_cert_iff_square_mod`, `qrCerts400_all_valid`, `valid_hecke_prefix_certifies_dirichlet_coeffs`, `valid_weierstrass_wedge_cert_implies_divisible` ($E(\mathbb{F}_\ell)$ group law + Matrix-Bezout) |
| `Rank3QuadratureMTTCAP.lean` | `general_quadrature_specializes_to_389a1`, `cert5077a1_direct_quadrature_gt_170`, `valid_mtt3_cert_closes_rank3_bridge_I`, `certMTT3_5077a1_valid`, `certified_5077a1_complete_bsd_rank3_cap` |
| `Rank3Weierstrass20Census.lean` | **20/20** Rank-3 wedge/height/`Reg_p`/Lavrik/Hecke certificates, **50/50** Rank-2 Weierstrass wedge + Hecke, `high_rank_and_sha4_weierstrass_hecke_wedge_certified` |

### 2. Computational Scripts (`PARI/GP` & `Python`)
- `audit_and_pinch.gp` & `heegner_tower_collapse.gp`: Audits $p$-adic tower drift vs. exact Iwasawa valuation pinches and Rank-2 trace Heegner collapse.
- `shadow_lines_and_census.gp`: Computes 5-adic Mazur–Rubin anticyclotomic shadow lines on `389a1` over $\mathbb{Q}(\sqrt{-11})$ and $\mathbb{Q}(\sqrt{-19})$ (`mod 125`) and the 12-curve Rank-2 census.
- `regulator_sweep_389a1.gp` & `projective_triangle_389a1.gp`: Sweeps all 92 ordinary primes $5 \le p \le 500$ on `389a1` and verifies the pairwise-transverse projective triangle $(L_{\mathrm{str}}, L_{-11}, L_{-19})$ modulo $125$.
- `nontrivial_sha_and_rank3.gp`: Certifies Rank-2 `#Ш = 4 = 2²` curves (`194040co6`, `194766c4`, `226005g3`), `3`-adic excess `v_3 = 2` on `182b3`, supersingular `p = 3` $D_{\mathrm{cris}}$ pinch on `5077a1`, and supersingular `p = 107` on `389a1`.
- `rank3_and_rank4_census.gp` & `large_scale_multirank_census.gp`: Verifies 50 Rank-2 curves, 20 Rank-3 curves, Rank-4 `234446a1`, and Rank-5 `19047851a1` (`72/72` exterior-power & Schneider regulator pass).
- `bsd_analytic_cap.gp` & `generate_analytic_cap_lean.gp`: Generates and verifies the 7-curve Cholesky height preconditioners, Lavrik $L^{(r)}(E,1)/r! \neq 0$ tail certificates ($M$ up to $2800$), and exact $p=5, q=625$ MTT modular-symbol witnesses exported to `AnalyticCAPCertificates.lean`.
- `generate_50curve_cap_lean.gp`: Deterministically emits `AnalyticCAP50Census.lean` covering all 50 optimal Rank-2 curves, 7 multi-rank flagship Schneider regulators, 12 `MTTPadicLCert(q=625)` distributions, and odd good-ordinary `#Ш[p^\infty] = p^2` witnesses.
- `generate_v4_rank3_weierstrass_cap.gp`: Deterministically emits `Rank3Weierstrass20Census.lean` (20 Rank-3 curves, 50 Rank-2 Weierstrass wedge/Hecke certificates, and 5 Sha-4 / Rank-4 / Rank-5 flagships), computing $E(\mathbb{F}_\ell)$ discrete logarithms of generator reductions.
- `bsd_rank2_engine.py` & `selmer_descent_model.py`: Python models for $p$-adic error propagation vs. finite-precision Selmer descent.
