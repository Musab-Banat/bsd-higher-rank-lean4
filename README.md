# BSD Higher-Rank Pinch, Non-CM Atlas & Strong $p$-adic BSD Laboratory (`v8.0.0`, `Lean 4.36.0`)

**Author:** Mus'ab Banat (Independent Researcher · ORCID: [`0000-0001-9132-3849`](https://orcid.org/0000-0001-9132-3849) · `mossab748@gmail.com`) · **License:** [CC-BY-4.0](LICENSE) · **Prior Lean 4 Methodology:** [`ns-comoving-leray-lean4`](https://doi.org/10.5281/zenodo.25050648) (`DOI: 10.5281/zenodo.25050648`)

A unified, zero-Mathlib `Lean 4.36.0` (strict 4-Tier TCB) and `C++17`/`PARI/GP`/`Python`/`SageMath` laboratory investigating the **strong and $p$-adic Birch and Swinnerton-Dyer (BSD) conjectures** across analytic ranks $r = 2, 3, 4, 5$, uniting structural Iwasawa pinches and in-kernel Weierstrass/Manin/Kurihara/Birch–Fricke CAP (`BSDRank2`) with deep non-CM `389a1` (`p < 50,000`, `p₂ = 32,667,367`, `P₁₉^Kol`) and an 8-curve prime-conductor atlas (`BSD2`).

> **Scope note (December 2026):** Following the December 19–20, 2026 announcement and independent Lean verification (Andrew Sutherland, MIT) of OpenAI's weak BSD and $\Sha$-finiteness proofs over $\mathbb{Q}$, the **strong BSD leading-coefficient formula**, exact $|\Sha(E/\mathbb{Q})|$, and higher-rank **$p$-adic BSD invariants** ($\Reg_p$, degenerate double zeros, Katz $e_2$ shifts, overconvergent mod-$p^2$ $L$-function digits, and explicit Kolyvagin/Kurihara classes) remain open in general. Phase IX (`v8.0.0`) adds zero-Mathlib $\omega_m$-deconvolution theory (`OmegaDeconvolution.lean`), Archimedean Strong BSD brackets (`StrongArchimedeanBSDCAP.lean`), a native-sieving 80-bit Bluestein FFT engine (`birch_mtt_fft.cpp`, reaching $q=300{,}763$ on `11197a1@67` and cross-checking `16/16` Phase VIII cases to `<= 7.88e-14`), an exhaustive Cremona census proving all **`9,487/9,487`** Rank-3 curves with $N < 500{,}000$ have `#Sha_an = 1`, three explicit Rank-3 CM congruent-number **`#Sha[2] = 4`** discoveries (`E_42486`, `E_68839`, `E_1020773`), and closes all hostile-audit findings (`C1–C6`, `M1–M3`).

- **Formal Verification (`lean_formalization/`):** **80 core `Lean 4` files** (`71` in `BSDRank2/`, `4` in `BSD2/`, `5` top-level) plus **18 Wave 6 `BSDCert/` files** (`98` total, **`266/266`** live 5-Gate certs in `BSDCert.Audit`!) with `Audit.lean` (**`106` `#print axioms` checks**: standard Lean axioms `propext`, `Classical.choice`, `Quot.sound` only in Tiers 1–2; 23 explicit Tier-3 `axiom`s for `389a1` in `BSD2/Core.lean`; zero `sorryAx` / `Lean.ofReduceBool` / `Lean.trustCompiler`), `Main.lean` (`lake exe bsdrank2`, Stages `[1]`–`[24]`), and isolated `OpenConjecture.lean` (sole `sorry`: `BSD2.sha389_finite`).
- **Phase VIII (`v7.0.0`) Strong $p$-adic BSD Breakthrough (Ranks 3–5):** **`src/cpp/birch_mtt_general.cpp`** (80-bit single-pass Fricke modular-symbol & MTT engine, `max_err < 1e-9`, `100%` $U_p$ exact) achieves **`16/16`** exact Strong $p$-adic BSD leading-term unit matches (`results/birch_mtt_phase8_results.txt`), incl. Rank-3 double zero **`24546a1@5`** (`v_5(Reg_5)=5`, `n=5`, `Up=500/500`, `22 == 22 mod 25`), `20888a1@13` (`e_2 ≡ 0`, `9 == 9 mod 13`), minimal Rank-4 **`234446a1@7`** (`v_7(Reg_7)=5`, `n=4`, `Up=294/294`, `3 == 3 mod 49`), and minimal Rank-5 **`19047851a1@5`** (`v_5(Reg_5)=6`, `n=4`, `Up=100/100`, `23 == 23 mod 25` via `ω₃(T)=(1+T)^{125}-1` deconvolution `+2·C(125,5)` pinned by `c1Raw=250`); **`20/20`** kernel `PadicRegulatorCert` (`r×r` Matrix-Bezout incl. `234446a1@157` & `19047851a1@1289,6067`), **`4/4`** in-kernel Birch–Fricke `U_p`+MTT derivations (`BirchFrickeMTTCAP`), and unified **Wave 3** (`BSDCertificatesV2` **`71/71`** PARI-audited + `TwoIsogenyDescent4Curves` **`28/28`** mod-16 obstructions).
- **Phase VII (`v6.0.0`) Computational Verification:** Complete `389a1` scans (`p < 50,000`, `28` SS `< 100k`, `195` anomalous `<= 62M`, `p₂ = 32,667,367`); 8-curve atlas **`9,816/9,816`** `< 10k`, **`232/232`** SS `< 100k`, **`11/11`** degenerate ordinary `< 100k` (`ps_general` `14/14` incl. `433a1@78467`, `643a1@91513`); `ps_rank3` (`5/5` incl. `5077a1@661`); Track 1B **22-curve** Rank-3/4/5 scan (`42 DEGEN_ORD`, `429 ANOM`); and Track 4 (`3/3` non-3-divisible cubic Kolyvagin + `8/8` Kurihara $\ord(\delta)=2$).
- **Manuscripts (`paper/`):** Main `v8.0.0` unified monograph [`bsd_higher_rank_pinch.pdf`](paper/bsd_higher_rank_pinch.pdf), *Math. Comp.* computational non-CM paper [`math_comp_noncm_bsd.pdf`](paper/math_comp_noncm_bsd.pdf), and *CPP/JAR* Lean 4 kernel paper [`cpp_lean4_bsd_kernel.pdf`](paper/cpp_lean4_bsd_kernel.pdf).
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
Entrypoints: `BSDRank2.lean`, `BSD2.lean`, `Audit.lean` (`106` `#print axioms` checks), `OpenConjecture.lean` (isolated Tier-4 `sorry`), and `Main.lean` (`bsdrank2` Stages `[1]`–`[24]`).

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
| `PrimeConductorAtlasCAP.lean` | Phase VI/VII unification of 8 prime-conductor curves (`N < 1000`), `all_11_settled_degenerate_ordinary_regs_certified` (`PadicRegulatorCert` incl. double zero `709a1@7`, `433a1@78467`, `643a1@91513`), `all_11_exceptional_atlas_entries_consistent`, `phase_vi_atlas_and_deep_389a1_kernel_certified` |
| `WeierstrassTorsionCAP.lean` | Phase VII Track 3a: in-kernel finite-field torsion elimination (`E(F_q)[p]=0`) across `75/75` lower-rank curves (`all_75_unconditional_lower_rank_torsion_free_certified`) |
| `Manin{Core,Part1..4,5077Base,5077s1..s4,5077mtt,ModularSymbol}CAP.lean` | Phase VII Track 3b: complete $\mathbb{P}^1(\mathbb{F}_N)$ Manin $2$/$3$-term, involution & Heilbronn $T_2 = a_2$ relations across 9 prime conductors (`all_9_prime_conductors_manin_T2_kernel_certified`, `all_prime_conductor_mtt_chunks_derived_in_kernel`) |
| `WeierstrassPadicHeightCAP.lean` | Phase VII Track 3c: `75/75` Weierstrass $p$-adic regulators + `12/12` degenerate Katz $e_2$ shifts incl. `5077a1@661` (`all_75_padic_regulators_from_weierstrass_certified`, `all_11_atlas_and_5077_katz_degeneracy_certified`) |
| `Kurihara{Core,Small,433,563s1..s2,709p5s1..s2,709p7_1..9,997b,Umbrella}CAP.lean`, `SS709p61_{1,2}CAP.lean`, `HigherRankAtlasCAP.lean` | Phase VII Tracks 1, 2 & 4: `8/8` Kurihara $\ord(\delta)=2$, `ssComp1_709a1_p61_kernel_vanishes`, `ssComp2_709a1_p61_kills_sha`, `3/3` cubic Kolyvagin non-3-divisibility, `11` Track-1B Rank 3/4/5 landmarks, `phase_vii_higher_rank_and_atlas_certified` |
| `HigherRankStrongBSDCAP.lean`, `BirchFrickeMTTCAP.lean` | **Phase VIII (`v7.0.0`, audit-hardened `v8.0.0`)**: `20/20` $r\times r$ `PadicRegulatorCert`, `16/16` `StrongPadicBSDCert` (incl. `c1Raw` + `ω₃` deconvolution, arbitrary-`e` `log_p`, `isPrimeNat`), `4/4` level-`n=3` in-kernel Birch–Fricke `U_p`+MTT derivations |
| `OmegaDeconvolution.lean`, `StrongArchimedeanBSDCAP.lean` | **Phase IX (`v8.0.0`)**: general zero-Mathlib `C(p^m,p) mod p^m = p^{m-1}` + sharpness + 4 landmark separations; `8/8` Cholesky rank 3–5 `HeightPosCert` & `9/9` outward-bracketed `StrongArchBSDCert` (`|rel| <= 1e-9`, `#Sha_an` square) |
| `BSDNonCMPhase1.lean`, `TateAlgorithmPGe5.lean`, `TwoIsogeny{1088j1,Descent4Curves}.lean`, `BSDCertificates{,V2}.lean` | **Wave 3**: Tate's algorithm (`p ≥ 5`), non-CM benchmarks, `71/71` PARI-audited 5-Gate certificates (`BSDCertV2.all_71_certs_verified`), and `28/28` mod-16 2-isogeny descent obstructions (`TwoIsogenyDescent4.all_28_obstructions_mod16`) |
| `BSD2/{CertsBase,CertsMid,Certs,Core}.lean` | Deep non-CM `389a1` (`48859..50000`, `28` supersingular `<100k`, `p₁=16231`, `p₂=32667367`, `P₁₉^Kol` mod `809`), `709a1@(5,7)`, explicit §6b parameter bridges & §7 consistency/independence (`section6_axioms_independent_of_shaFinite`) |

### 2. Computational Engines (`src/cpp/`, `src/gp/`, `src/python/`, `src/sage/`)
- `src/cpp/{birch_mtt_fft,birch_mtt_general,ordinary_50k,supersing_all,ps_16231,ps_general,ps_rank3,atlas_supersing_ord,multirank_reg_scan,harvey_e2_and_anomalous,hunt_sibling}.cpp`: Single-pass 80-bit Birch–Fricke modular-symbol & MTT engine (bypassing PARI `msfromell` 1.5 GB wall), AVX2/scalar symmetry-folded Manin symbol evaluators, 1-pass leaf-peeled & checkpointed 2D-NTT Pollack--Stevens overconvergent mod-$p^2$ solvers (rank 2 and rank 3), `<10k` ordinary + `<100k` supersingular atlas scanner, multi-rank degeneracy scanner (`22` curves, ranks 3--5), $O(p/12)$ Katz--Serre--Ramanujan $e_2 \bmod p$ solver, and $O(\log p)$ division-polynomial scanner ($\le 62\mathrm{M}$).
- `src/gp/export_and_verify_inputs.gp`: Deterministic $\mathbb{P}^1(\mathbb{F}_N)$ export and Manin/$T_2$ audit across all 8 prime-conductor curves (`err2=err3=erri=errT2=0`), matching `data/p1_*.txt` byte-for-byte.
- `src/gp/{audit_and_pinch,heegner_tower_collapse,shadow_lines_and_census,regulator_sweep_389a1,projective_triangle_389a1,nontrivial_sha_and_rank3,rank3_and_rank4_census,large_scale_multirank_census}.gp`: Phase I--II Iwasawa pinch, shadow lines (`mod 125`), projective triangle, $\#\Sha = 4$ / visibility, and 72-curve multi-rank sweeps.
- `src/gp/{bsd_analytic_cap,generate_analytic_cap_lean,generate_50curve_cap_lean,generate_v4_rank3_weierstrass_cap,generate_v6_torsion_cap,generate_v6_manin_cap,generate_v6_height_cap,generate_v6_higher_rank_atlas_cap,generate_v7_strong_pbsd_cap}.gp`: Deterministic emitters for Phase III--VIII Lean kernel CAP certificates.
- `src/gp/{rank2_atlas_100k,anomalous_62M,verify_32667367,kolyvagin_point_d7_p5,kolyvagin_multicurve,multirank_degeneracy_atlas,kurihara,higher_gz_twist7}.gp`: Deep non-CM `389a1` ($< 62\mathrm{M}$), $p_2 = 32{,}667{,}367$, quintic $P_{19}^{\mathrm{Kol}}$, cubic multi-curve Kolyvagin/Kurihara Track 4, and 8-curve $< 100\mathrm{k}$ atlas verification scripts.
- `src/python/{crosscheck_independent,bsd_rank2_engine,selmer_descent_model}.py` & `src/sage/crosscheck_sagemath.py`: Independent pure-Python BigInt Manin + formal-group + $P_{19}^{\mathrm{Kol}}$ verifier, derived-Heegner descent models, and SageMath referee cross-checks.

---

## Authorship & AI Assistance Disclosure

- **Author:** Mus'ab Banat (Independent Researcher, ORCID: [0000-0001-9132-3849](https://orcid.org/0000-0001-9132-3849)).
- **AI Assistance Disclosure:** This repository and its accompanying documentation were developed by the sole human author with documented assistance from AI coding and mathematical-research assistants (*Google Antigravity* and *Google Gemini*) for code/script drafting, Lean 4 proof-tactic exploration, verification automation, and manuscript preparation. All mathematical claims, scope boundaries, limitations, and formal kernel audits are explicitly separated and independently reviewed.
