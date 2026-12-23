# LEMMAS_VERIFIED.md — Strong BSD Higher-Rank Non-CM Lab

> **Honesty Gate:** «لم أثبت المسألة» — Strong Birch and Swinnerton-Dyer (leading coefficient formula over $\mathbb{Q}$ for non-CM curves of rank $r \ge 2$) remains open in general. All `Sha[p^∞] = 0` conclusions derived from 5-gate certificates are **conditional on BCS / Schneider** ($p$-adic BSD / Iwasawa main conjecture), and `v_p(L_p^(r))`, `v_p(Reg_p)` rely on **PARI/GP** as an external oracle.

## 1. Latest Verified CI Baseline
- **Repository:** `Musab-Banat/bsd-higher-rank-lean4` (`main`)
- **Verified Commit:** `2bede68` (`Wave 17`)
- **GitHub Actions Run:** `CI #103` (`#51373358605`) — **SUCCESS (GREEN, `2m 26s`)**
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Verified Counts:** **`366` unique `CI-VERIFIED` 5-gate certificates** + **`166/166` semantically sound 2-isogeny spaces** (`0` orphan `.lean` files).
- **Axiom Enforcement:** Strict allowlist `{propext, Classical.choice, Quot.sound}` on `BSDRank2.lean` (`201` `#print axioms` at `CI #103`, `207` staged with `VerticalSoundness.lean`) and `BSDCert/Audit.lean` (`46` `#print axioms`), plus explicit 23-axiom `BSD2_TIER3_AXIOMS` allowlist + forbidden-construct grep guard on `Audit.lean` via `scripts/audit_axioms.py` (`0 sorryAx`, `0 native_decide`, `0 _native.*`, `0 ofReduceBool`, `0 trustCompiler`).

## 2. Verified Lemma Registry (Reusable Bricks)

| Module / Theorem | TCB Tier | Axiom Footprint | CI Status | Reuse Notes |
|---|---|---|---|---|
| `BSDCert.Core.powModBits` / `powMod` / `legendre` / `vpNat` / `checkCert` | Tier 1 | Pure kernel (`∅` / standard) | `CI-VERIFIED` (`CI #103`, `2bede68`) | Structural-recursion LSB-first modular exp (zero `WellFounded.fix`) |
| `BSDCert.all_append_true` / `length_append_eq` | Tier 1 | `{propext, Quot.sound}` | `CI-VERIFIED` (`CI #103`, `2bede68`) | $O(1)$ batch composition without kernel re-reduction |
| `BSDCert.all_certs_count` (`= 323`) & `all_certs_verified` (`Batch01..20`) | Tier 2 | `{propext, Classical.choice, Quot.sound}` | `CI-VERIFIED` (`CI #103`, `2bede68`) | 323 legacy 5-gate certs (`data/bsd_5gate_certs_v7.csv`), including `Batch20` |
| `BSDCertCoreV2` (`anomalous_hasse_lt_sq`, `anomalous_euler_vp_le_one`, `checkCertV2`, `wave8_tampole_verified`) | Tier 1–2 | `{propext, Quot.sound}` | `CI-VERIFIED` (`CI #103`, `2bede68`) | Signed `vLp/vReg : Int`, odd-step `isPrimeNat`, Hasse/coprimality guards, **+4** Wave-8 TamPole certs (`1466b1@5..2757a1@5`) -> **327** |
| `BSDCertStrictV2` (`all_323_extra_v2_verified`, `all_323_strict_verified`, `total_327_strict_certs_count`) | Tier 1–2 | `{propext, Classical.choice, Quot.sound}` | `CI-VERIFIED` (`CI #82`, `9fdcf2b`) | Upgrades all 323 legacy certs to strict `CoreV2` guards (primality, Hasse, coprimality) in $O(1)$ |
| `TwoIsogenyDescent20Curves` (20 curves, 134 obstructions) | Tier 2 | Pure kernel (zero axioms) | `CI-VERIFIED` (`CI #103`, `2bede68`) | Precomputed `sqs` mod `m` ($O(m^2)$); unconditional 2-isogeny rank upper bound |
| `TwoIsogenyDescent16Curves` (16 curves, 108 obstructions) | Tier 2 | `{propext, Classical.choice, Quot.sound}` | `CI-VERIFIED` (`CI #103`, `2bede68`) | Fixed `whnf` timeout via $O(m^2)$ `sqs` lookup (`9fb41df`); wired in `BSDRank2.lean` |
| `TwoIsogenyDescentWave8_4Curves` (`2725d1..2793a1`, 32 obstructions) | Tier 2 | `{propext, Classical.choice, Quot.sound}` | `CI-VERIFIED` (`CI #103`, `2bede68`) | Wired into `BSDRank2.lean`; sharp bound $\|S^{(\phi)}\|\|S^{(\hat\phi)}\| \le 16$ |
| `TwoIsogenySoundness` (`obstructedLocal_arch_sound`, `obstructedLocal_mod_sound`) | Tier 1 | `{propext, Classical.choice, Quot.sound}` | `CI-VERIFIED` (`CI #103`, `2bede68`) | Semantic soundness closing Boolean-only gap with explicit `0 < s.m`, `0 < s.p`, `s.p ∣ s.m` lifting |
| `TwoIsogenyWave8Soundness` (`wave8_all_32_valid_spec`, `wave8_all_32_semantically_sound`) | Tier 1 | Standard only | `CI-VERIFIED` (`CI #82`, `9fdcf2b`) | Kernel-verifies `m=0 ∨ (p>0 ∧ p∣m)` on all 32 Wave-8 spaces |
| `TwoIsogeny20Soundness` (`curves20_all_134_valid_spec`, `curves20_all_134_semantically_sound`) | Tier 1 | Standard only | `CI-VERIFIED` (`CI #82`, `9fdcf2b`) | Kernel-verifies `m=0 ∨ (p>0 ∧ p∣m)` on all 134 spaces (`1088j1`–`2688q1`), closing **166/166 spaces** |
| `BSDCertWave11` (`wave11_anom_count`, `wave11_anom_verified`) | Tier 2 | Standard only | `CI-VERIFIED` (`CI #82/#85`, `ae9bc1b`) | **+4** anomalous certs (`446d1@17`, `1028a1@13`, `709a1@29`, `997c1@23`) -> **331** |
| `BSDCertWave12` (`wave12_count`, `wave12_verified`) | Tier 2 | Standard only | `CI-VERIFIED` (`CI #88`, `8b27674`) | **+7** certs including first `p=31` (`389a1@31, 433a1@31, 446d1@29, 681c1@19/23, 709a1@19/23`) -> **338** |
| `BSDCertWave13` (`wave13_count`, `wave13_verified`) | Tier 2 | Standard only | `CI-VERIFIED` (`CI #91`, `c704b4c`) | **+8** certs breaking `p=37, 41, 43` (`389a1@37/41/43, 433a1@37, 563a1@29, 571b1@29, 643a1@29, 707a1@23`) -> **346** |
| `BSDCertWave14` (`wave14_count`, `wave14_verified`) | Tier 2 | Standard only | `CI-VERIFIED` (`CI #94`, `5ac12e9`) | **+5** certs crossing 350 (`563a1@31, 571b1@31, 643a1@31, 655a1@23, 664a1@19`) -> **351** |
| `BSDCertWave15` (`wave15_count`, `wave15_verified`) | Tier 2 | Standard only | `CI-VERIFIED` (`CI #97`, `4ebae26`) | **+5** certs (`718b1@19, 794a1@19, 817a1@23, 916c1@17, 944e1@17`) -> **356** |
| `BSDCertWave16` (`wave16_count`, `wave16_verified`) | Tier 2 | Standard only | `CI-VERIFIED` (`CI #100`, `364279b`) | **+4** certs on `N=997` (`997b1@17/19, 997c1@17/19`) -> **360** |
| `BSDCertWave17` (`wave17_count`, `wave17_verified`) | Tier 2 | Standard only | `CI-VERIFIED` (`CI #103`, `2bede68`) | **+6** certs at `p=17` (`1077a1, 1132a1, 1137a1, 1141a1, 1143c1, 1171a1`) -> **366** |
| `BSDRank2.omega_deconv_kills_linear_term` / `deconv_restores_exact_leading_coeff` | Tier 1 | Standard only | `CI-VERIFIED` (`CI #103`, `2bede68`) | Exact $\omega$-deconvolution separating double-zero regulator degeneracy from genuine $\mathrm{Sha}$ |
| `BSDRank2.strong_pbsd_cert_forces_sha_trivial` & `phase_viii_strong_pbsd_breakthrough_certified` | Tier 2 | Standard only | `CI-VERIFIED` (`CI #103`, `2bede68`) | Higher-rank Strong $p$-BSD certificate soundness (ranks 2–5 landmarks) |
| `BSDRank2.valid_strong_arch_bsd_cert_sound` & `phase_ix_archimedean_strong_bsd_certified` | Tier 2 | Standard only | `CI-VERIFIED` (`CI #103`, `2bede68`) | Archimedean Strong BSD certificate soundness |
| `BSD2.heegner_cannot_upper_bound_rank2` & `plecticDet_rational_rank2_vanishes` | Tier 1 | Standard only | `CI-VERIFIED` (`CI #103`, `2bede68`) | Structural no-go lemmas (rank-2 Heegner & rational plectic obstructions) |
| `BSD2.section6_axioms_consistent` & `section6_axioms_independent_of_shaFinite` | Tier 3 | Explicit interface (`23` `BSD2.*` axioms) | `CI-VERIFIED` (`CI #103`, `2bede68`) | Non-circularity & independence of Tier-3 external inputs |
| `OpenConjecture.lean` (`BSD2.sha389_finite`) | Tier 4 | Isolated `sorry` | Isolated | Intentionally excluded from `Audit.lean`; marks open conjecture boundary |
| `BSDCertVertical` (`isPrimeNat_sound`, `obstructedLocal_mod_int_sound`, `weierstrass_disc_nonzero_mod`, `ap_provenance_sound`, `singular_counterexample_rejected`, `wave8_wave11_ap_provenance_verified`) | Tier 1 | Standard only (staged) | `UNCOMPILED` (Layer-1 PASS; pending Wave-18 CI) | Closes 3 vertical soundness bridges: `isPrimeNat` soundness, `Int` lift of `obstructedLocal_mod_sound`, and minimal Weierstrass `ap` provenance guarded by `disc ≢ 0 (mod q)` |

## 3. Rejected Dead-Ends & Red-Team Obstructions (Do Not Repeat)
- **`[DEAD-END | Docstring-Before-Import]`:** Placing `/-! ... -/` module docstrings **before** `import` lines fails Lean `4.36.0` header parsing (`CI #72`). **Fix:** always place all `import` lines at the very top of every `.lean` file (`906f717`, `CI #73 GREEN`).
- **`[DEAD-END | Nested-Docstring-Comment-CI77]`:** Writing literal `/-!` inside a `/-! ... -/` module docstring opens a nested Lean 4 block comment and causes `unterminated comment` at EOF (`CI #77`, `4873994`). **Fix:** stack-based nested block-comment parser in Layer-1 auditor (`final_depth == 0`, `min_depth >= 0`).
- **`[DEAD-END | Mathlib-ByContra-In-Core]`:** Calling Mathlib's `by_contra` tactic inside pure Core Lean 4 files (zero Mathlib imports) fails compilation and can leak `sorryAx`. **Fix:** replace with standard Core Lean 4 `if h : ... then ... else ...` (`906f717`, `CI #73 GREEN`).
- **`[DEAD-END | ModSound-NoDiv-p|m]`:** Stating modular semantic soundness for `obstructedLocal` without requiring `0 < s.m`, `0 < s.p`, and **`s.p ∣ s.m`** is **FALSE** — counterexample: `m = 16, p = 3, z = t = 19` (`19 % 3 = 1 ≠ 0` yet `19 % 16 = 3 ≡ 0 (mod 3)`). **Fix:** require `0 < s.m`, `0 < s.p`, `s.p ∣ s.m` in `TwoIsogenySoundness.obstructedLocal_mod_sound` (`CI #73 GREEN`), lifted to `∀ w z t : Int` in `BSDCertVertical.obstructedLocal_mod_int_sound`.
- **`[DEAD-END | Singular-Weierstrass-Mod-q]`:** Accepting `ap = q - affPointCount` without checking `disc % q ≠ 0` accepts singular models such as `y² = x³ mod 5` (`disc % 5 = 0`, `5 - affPointCount = 0`). **Fix:** `BSDCertVertical.ap_provenance_sound` & `singular_counterexample_rejected`.
- **`[DEAD-END | vReg:Nat-TamPole]`:** Modeling `vReg : Nat` in `BSDCert/Core.lean` silently blocks anomalous primes with negative $p$-adic regulator poles (`v_5(Reg_5) = -1` on `1466b1@5..2757a1@5`). **Fix:** `BSDCertCoreV2` with `vLp, vReg : Int` (`CI #73 GREEN`).
- **`[DEAD-END | Anomalous-NoHasse]`:** Claiming $v_p(p + 1 - a_p) \le 1$ without requiring $p \ge 5$ and $a_p^2 \le 4p$ is **FALSE** — counterexample: $p = 2, a_2 = -1 \implies p + 1 - a_2 = 4 = 2^2 \implies v_2 = 2$. **Fix:** `anomalous_hasse_lt_sq` + `anomalous_euler_vp_le_one` (`CI #73 GREEN`).
- **`[DEAD-END | Manifest-Whitespace-Mismatch-CI84]`:** Formatting drift in web edits breaks `MANIFEST.sha256` (`e9f3f80`, `CI #84`). **Fix:** always verify live raw file SHA-256 via `curl | sha256sum`.
- **`[DEAD-END | PARI-Stack-2.5GB]`:** `ellpadicL(E, p, 3, 0, 2)` overflows `parisizemax = 2.5 GB` for `1094a1@19`, `655a1@43`, `389a1@47`, `389a1@53`, `433a1@41/43`, `707a1@29`, `718b1@29`, `1028a1@19`, `1034a1@19`, `1070a1@17`, `1102a1@17`.
- **`[DEAD-END | SlowTrialDiv-Decide]`:** Using `+1` trial division in `isPrimeNat` wastes kernel reduction steps; namespace `BSDCertV2` collides with `BSDCertificatesV2.lean`. **Fix:** `BSDCertCoreV2` + odd-step `+2` `isPrimeOddAux` (`CI #73 GREEN`).
- **`[DEAD-END | Orphan-Lean-Files]` & `[DEAD-END | Blacklist-Grep-Only]` & `[DEAD-END | Stale-Manifest-CI66]`:** Resolved via 0-orphan Layer-1 gate, strict `scripts/audit_axioms.py`, and synced `MANIFEST.sha256` (`CI #67`–`#103 GREEN`).
