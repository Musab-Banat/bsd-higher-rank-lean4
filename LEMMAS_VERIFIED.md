# LEMMAS_VERIFIED.md — Strong BSD Higher-Rank Non-CM Lab

> **Honesty Gate:** «لم أثبت المسألة» — Strong Birch and Swinnerton-Dyer (leading coefficient formula over $\mathbb{Q}$) remains open in general. All `Sha[p^∞] = 0` conclusions derived from 5-gate certificates are **conditional on BCS / Schneider** ($p$-adic BSD / Iwasawa main conjecture), and `v_p(L_p^(r))`, `v_p(Reg_p)` rely on **PARI/GP** as an external oracle.

## 1. Latest Verified CI Baseline
- **Repository:** `Musab-Banat/bsd-higher-rank-lean4` (`main`)
- **Verified Commit:** `dd5b956` (`2026-12-21T07:30:13Z`)
- **GitHub Actions Run:** `#50751769314` (`Verify BSD Higher-Rank Non-CM Lab (v8.0.0)`) — **SUCCESS**
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Axiom Allowlist (Tier 1 & Tier 2):** `{propext, Classical.choice, Quot.sound}` only (`0 sorryAx`, `0 native_decide`, `0 _native.*`, `0 ofReduceBool`, `0 trustCompiler`).

## 2. Verified Lemma Registry (Reusable Bricks)

| Module / Theorem | TCB Tier | Axiom Footprint | CI Status | Reuse Notes |
|---|---|---|---|---|
| `BSDCert.Core.powModBits` / `powMod` / `legendre` / `vpNat` / `checkCert` | Tier 1 | Pure kernel (`∅` / standard) | PASS (`dd5b956`) | Structural-recursion LSB-first modular exp (zero `WellFounded.fix`) |
| `BSDCert.all_append_true` / `length_append_eq` | Tier 1 | `{propext, Quot.sound}` | PASS (`dd5b956`) | O(1) batch composition without kernel re-reduction |
| `BSDCert.all_certs_count` (`= 308`) & `all_certs_verified` (`Batch01..19`) | Tier 2 | `{propext, Classical.choice, Quot.sound}` | PASS (`dd5b956`) | 308 live 5-gate certs across 98 non-CM rank-2/3 curves (`data/bsd_5gate_certs_v6.csv`) |
| `TwoIsogenyDescent20Curves` (20 curves `1088j1..2688q1`, 134 obstructions) | Tier 2 | Pure kernel (zero axioms) | PASS (`dd5b956`) | Precomputed `sqs` mod `m` ($O(m^2)$); unconditional 2-isogeny rank upper bound |
| `BSDRank2.omega_deconv_kills_linear_term` / `deconv_restores_exact_leading_coeff` | Tier 1 | Standard only | PASS (`dd5b956`) | Exact $\omega$-deconvolution separating double-zero regulator degeneracy from genuine $\mathrm{Sha}$ |
| `BSDRank2.strong_pbsd_cert_forces_sha_trivial` & `phase_viii_strong_pbsd_breakthrough_certified` | Tier 2 | Standard only | PASS (`dd5b956`) | Higher-rank Strong $p$-BSD certificate soundness (ranks 2–5 landmarks) |
| `BSDRank2.valid_strong_arch_bsd_cert_sound` & `phase_ix_archimedean_strong_bsd_certified` | Tier 2 | Standard only | PASS (`dd5b956`) | Archimedean Strong BSD certificate soundness |
| `BSD2.heegner_cannot_upper_bound_rank2` & `plecticDet_rational_rank2_vanishes` | Tier 1 | Standard only | PASS (`dd5b956`) | Structural no-go lemmas (rank-2 Heegner & rational plectic obstructions) |
| `BSD2.section6_axioms_consistent` & `section6_axioms_independent_of_shaFinite` | Tier 3 | Explicit interface | PASS (`dd5b956`) | Non-circularity & independence of Tier-3 external inputs (`skinnerUrban`, `katoDiv`) |
| `OpenConjecture.lean` (`BSD2.sha389_finite`) | Tier 4 | Isolated `sorry` | Isolated | Intentionally excluded from `Audit.lean`; marks open conjecture boundary |

## 3. Wave 8 Staged Additions (Pending CI Compilation on `main`)
- `BSDCert.Batch20` (`lean_formalization/BSDCert/Batch20.lean`): **15 new certificates** (`3073b1@5`, `4069b1@5` non-anomalous Tamagawa poles `v_5(tam)=1` + 13 `Wave8X` certs `2059a1..2181a1`), bringing total Core-compatible certs to **323** (`data/bsd_5gate_certs_v7.csv`). Status: `UNCOMPILED_LOCALLY (pending CI)`.
- `TwoIsogenyDescentWave8` (`lean_formalization/BSDRank2/TwoIsogenyDescentWave8_4Curves.lean`): **4 new curves** (`2725d1, 2736h1, 2742c1, 2793a1`, **32 pure-Python obstructions**, each achieving sharp bound $2^{r+2} \le 16$), bringing census to **24 curves / 166 obstructions**. Status: `UNCOMPILED_LOCALLY (pending CI)`.
- `data/bsd_5gate_anom_tampole_wave8.csv`: **4 simultaneous anomalous + Tamagawa-pole certificates** (`1466b1@5, 1594a1@5, 1957a1@5, 2757a1@5`, all with `ap = -4`, `v_5(tam) = 1`, `v_5(Reg_5) = -1`, `v_5(L_5) = 2 = -1 + 2 + 1`, `ratio_mod_5 = 1`).

## 4. Ruled-Out Dead Ends & Self-Caught Obstructions (Do Not Repeat)
1. **Forbidden `native_decide` / `_native.*` / `WellFounded.fix`:** Rejected by `scripts/audit_axioms.py`. Always use structural-recursion `powModBits` and `by decide`.
2. **`FiveGateCert.vReg : Nat` blocks negative regulator valuations (Wave 8 self-caught):** At simultaneous anomalous + Tamagawa-pole primes (`1466b1@5`, `1594a1@5`, `1957a1@5`, `2757a1@5`), `v_5(Reg_5) = -1` cancels part of the `+2` Euler-factor valuation and `+1` Tamagawa valuation (`v_5(L_5) = 2`). Do NOT insert `vReg = -1` into `BSDCert.Core.FiveGateCert` until `vReg` is generalized to `Int` in a dedicated Core v2 upgrade.
3. **Heegner points cannot upper-bound rank $\ge 2$:** Already formalized in `BSD2.heegner_cannot_upper_bound_rank2`.
