# LEMMAS_VERIFIED.md — Strong BSD Higher-Rank Non-CM Lab

> **Honesty Gate:** «لم أثبت المسألة» — Strong Birch and Swinnerton-Dyer (leading coefficient formula over $\mathbb{Q}$ for non-CM curves of rank $r \ge 2$) remains open in general. All `Sha[p^∞] = 0` conclusions derived from 5-gate certificates are **conditional on BCS / Schneider** ($p$-adic BSD / Iwasawa main conjecture), and `v_p(L_p^(r))`, `v_p(Reg_p)` rely on **PARI/GP** as an external oracle.

## 1. Latest Verified CI Baseline
- **Repository:** `Musab-Banat/bsd-higher-rank-lean4` (`main`)
- **Verified Commit:** `b0e898f` (`2026-12-22T20:00:01Z`)
- **GitHub Actions Run:** `CI #67` (`#51145006478`, `Verify BSD Higher-Rank Non-CM Lab (v8.0.0)`) — **SUCCESS (GREEN)**
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Axiom Enforcement:** Strict allowlist `{propext, Classical.choice, Quot.sound}` on `BSDRank2.lean` and `BSDCert/Audit.lean`, plus explicit 23-axiom `BSD2_TIER3_AXIOMS` allowlist + forbidden-construct grep guard on `Audit.lean` via `scripts/audit_axioms.py` (`0 sorryAx`, `0 native_decide`, `0 _native.*`, `0 ofReduceBool`, `0 trustCompiler`).

## 2. Verified Lemma Registry (Reusable Bricks)

| Module / Theorem | TCB Tier | Axiom Footprint | CI Status | Reuse Notes |
|---|---|---|---|---|
| `BSDCert.Core.powModBits` / `powMod` / `legendre` / `vpNat` / `checkCert` | Tier 1 | Pure kernel (`∅` / standard) | `CI-VERIFIED` (`CI #67`, `b0e898f`) | Structural-recursion LSB-first modular exp (zero `WellFounded.fix`) |
| `BSDCert.all_append_true` / `length_append_eq` | Tier 1 | `{propext, Quot.sound}` | `CI-VERIFIED` (`CI #67`, `b0e898f`) | $O(1)$ batch composition without kernel re-reduction |
| `BSDCert.all_certs_count` (`= 323`) & `all_certs_verified` (`Batch01..20`) | Tier 2 | `{propext, Classical.choice, Quot.sound}` | `CI-VERIFIED` (`CI #67`, `b0e898f`) | Upgraded from 308 (`dd5b956`) to **323** live 5-gate certs (`data/bsd_5gate_certs_v7.csv`), including `Batch20` |
| `TwoIsogenyDescent20Curves` (20 curves, 134 obstructions) | Tier 2 | Pure kernel (zero axioms) | `CI-VERIFIED` (`CI #67`, `b0e898f`) | Precomputed `sqs` mod `m` ($O(m^2)$); unconditional 2-isogeny rank upper bound |
| `TwoIsogenyDescent16Curves` (16 curves, 108 obstructions) | Tier 2 | `{propext, Classical.choice, Quot.sound}` | `CI-VERIFIED` (`CI #67`, `b0e898f`) | Fixed `whnf` timeout via $O(m^2)$ `sqs` lookup (`9fb41df`); wired in `BSDRank2.lean` |
| `TwoIsogenyDescentWave8_4Curves` (`2725d1..2793a1`, 32 obstructions) | Tier 2 | `{propext, Classical.choice, Quot.sound}` | `CI-VERIFIED` (`CI #67`, `b0e898f`) | Wired into `BSDRank2.lean` (`df88eab`); sharp bound $\|S^{(\phi)}\|\|S^{(\hat\phi)}\| \le 16$ |
| `BSDRank2.omega_deconv_kills_linear_term` / `deconv_restores_exact_leading_coeff` | Tier 1 | Standard only | `CI-VERIFIED` (`CI #67`, `b0e898f`) | Exact $\omega$-deconvolution separating double-zero regulator degeneracy from genuine $\mathrm{Sha}$ |
| `BSDRank2.strong_pbsd_cert_forces_sha_trivial` & `phase_viii_strong_pbsd_breakthrough_certified` | Tier 2 | Standard only | `CI-VERIFIED` (`CI #67`, `b0e898f`) | Higher-rank Strong $p$-BSD certificate soundness (ranks 2–5 landmarks) |
| `BSDRank2.valid_strong_arch_bsd_cert_sound` & `phase_ix_archimedean_strong_bsd_certified` | Tier 2 | Standard only | `CI-VERIFIED` (`CI #67`, `b0e898f`) | Archimedean Strong BSD certificate soundness |
| `BSD2.heegner_cannot_upper_bound_rank2` & `plecticDet_rational_rank2_vanishes` | Tier 1 | Standard only | `CI-VERIFIED` (`CI #67`, `b0e898f`) | Structural no-go lemmas (rank-2 Heegner & rational plectic obstructions) |
| `BSD2.section6_axioms_consistent` & `section6_axioms_independent_of_shaFinite` | Tier 3 | Explicit interface (`23` `BSD2.*` axioms) | `CI-VERIFIED` (`CI #67`, `b0e898f`) | Non-circularity & independence of Tier-3 external inputs |
| `OpenConjecture.lean` (`BSD2.sha389_finite`) | Tier 4 | Isolated `sorry` | Isolated | Intentionally excluded from `Audit.lean`; marks open conjecture boundary |
| `BSDCertCoreV2` (`anomalous_hasse_lt_sq`, `anomalous_euler_vp_le_one`, `checkCertV2`, `wave8_tampole_verified`) | Tier 1–2 | Standard only (staged) | `UNCOMPILED` (Layer-1 PASS; pending `CI #68`) | Namespace `BSDCertCoreV2`, signed `vLp/vReg : Int`, fast odd-step `isPrimeNat`, Hasse/coprimality guards, 4 Wave-8 TamPole certs (`1466b1@5..2757a1@5`) |
| `TwoIsogenySoundness` (`obstructedLocal_arch_sound`, `obstructedLocal_mod_sound`) | Tier 1 | Standard only (staged) | `UNCOMPILED` (Layer-1 PASS; pending `CI #68`) | Semantic soundness closing Boolean-only `all obstructedLocal = true` gap, with explicit `0 < s.m`, `0 < s.p`, `s.p ∣ s.m` lifting via `Nat.mod_mod_of_dvd` |

## 3. Rejected Dead-Ends & Red-Team Obstructions (Do Not Repeat)
- **`[DEAD-END | ModSound-NoDiv-p|m]`:** Stating modular semantic soundness for `obstructedLocal` without requiring `0 < s.m`, `0 < s.p`, and **`s.p ∣ s.m`** is **FALSE** — counterexample: `m = 16, p = 3, z = t = 19` (`19 % 3 = 1 ≠ 0` so `(19, 19)` is primitive mod 3, yet `19 % 16 = 3 ≡ 0 (mod 3)`, so `obstructedLocal` skips it). **Fix:** require `0 < s.m`, `0 < s.p`, `s.p ∣ s.m` in `TwoIsogenySoundness.obstructedLocal_mod_sound` (verified on 100% of all 166 modular spaces).
- **`[DEAD-END | vReg:Nat-TamPole]`:** Modeling `vReg : Nat` in `BSDCert/Core.lean` silently blocks anomalous primes with negative $p$-adic regulator poles (`v_5(Reg_5) = -1` on `1466b1@5`, `1594a1@5`, `1957a1@5`, `2757a1@5`). **Fix:** generalize `vLp` and `vReg` to `Int` in `BSDCert/CoreV2.lean` (`namespace BSDCertCoreV2`).
- **`[DEAD-END | Anomalous-NoHasse]`:** Claiming $v_p(p + 1 - a_p) \le 1$ without requiring $p \ge 5$ and the Hasse bound $a_p^2 \le 4p$ is **FALSE** — counterexample: $p = 2, a_2 = -1 \implies p + 1 - a_2 = 4 = 2^2 \implies v_2 = 2$. **Fix:** require `p ≥ 5` and `ap * ap ≤ 4 * p` in `anomalous_hasse_lt_sq` and `anomalous_euler_vp_le_one`.
- **`[DEAD-END | SlowTrialDiv-Decide]`:** Using `+1` trial division (`d -> d + 1`) inside `isPrimeNat` wastes kernel reduction steps in `by decide`; also naming the namespace `BSDCertV2` collides with `BSDCertificatesV2.lean`. **Fix:** rename to `BSDCertCoreV2` and use odd-step `+2` loop (`isPrimeOddAux`).
- **`[DEAD-END | Orphan-Lean-Files]`:** Leaving `.lean` modules unimported in root `BSDRank2.lean` / `BSDCert/Audit.lean` bypasses CI compilation and `#print axioms` checks. **Fix:** enforce 0 orphan `.lean` files in Layer-1 pre-push gate.
- **`[DEAD-END | Blacklist-Grep-Only]`:** Relying solely on `grep` blacklists in `scripts/verify_fast.sh` missed `_native.*` symbols emitted by `native_decide`/`bv_decide`. **Fix:** strict Python allowlist (`scripts/audit_axioms.py`) on `BSDRank2.lean`, `BSDCert/Audit.lean`, and `Audit.lean` (`--allow-bsd2-tier3`).
- **`[DEAD-END | Stale-Manifest-CI66]`:** Modifying `lean_formalization/BSDRank2.lean` (`df88eab`) without updating its SHA-256 in `MANIFEST.sha256` caused `CI #66` to fail at `sha256sum -c`. **Fix:** resolved in `b0e898f` (`CI #67 GREEN`).
