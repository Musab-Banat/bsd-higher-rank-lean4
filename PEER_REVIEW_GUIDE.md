# Peer Review & Independent Audit Guide — `bsd-higher-rank-lean4`

> **Honesty Gate:** «لم أثبت المسألة» — Strong Birch and Swinnerton-Dyer (the exact leading-coefficient formula over $\mathbb{Q}$ for non-CM elliptic curves of rank $r \ge 2$) **remains open**.

## 1. December 2026 Literature Baseline & Strict Scope
- **What IS covered in December 2026 (external to this repo):**
  - OpenAI Family 386 in Lean 4 (independently checked in `48/48` verification checks by Andrew Sutherland, MIT) addresses **Weak BSD over $\mathbb{Q}$**, **finiteness of $\mathrm{Sha}(E/\mathbb{Q})$**, and **finiteness of $\mathrm{Sha}$ for abelian varieties**.
  - OpenAI Scope 387 (`openai/math@a2bbc6fd79ca`, `PR #12`, Lean `v4.34.1`, Mathlib `v4.34.1`, standard axioms only): following the Dec 31 `opacity` fix, both Andrew Sutherland (MIT, `full-bsd`, **`88/88`** kernel checks on `2027-01-01`) and Michael Rubinstein (Waterloo, **`18,108/18,108`** replay & **`11/11`** Comparator) report **100% independent machine verification directly on the published commit** (including `NumberFieldBSD.lean`, while `Family 389` remains unverified externally). Independent human peer review, formal-statement audit, and Clay Mathematics Institute adjudication remain separate from machine checking.
- **What REMAINS OPEN:** **Strong BSD** — the exact leading-coefficient formula over $\mathbb{Q}$ (determining $|\mathrm{Sha}(E/\mathbb{Q})|$, exact $p$-adic leading terms, and non-CM higher-rank $r \ge 2$ invariants) remains open in general.
- **What THIS repository does (strictly separated in `RESEARCH_CLAIMS.csv`, Classes A–E):**
  - **Class A (`CI-VERIFIED`, unconditional pure Lean `4.36.0` Core, `0` Mathlib):** `BSDCert/CoreV2.lean` (`anomalous_hasse_lt_sq`, `anomalous_euler_vp_le_one`, `checkCertV2_implies_anomalous_euler_bound`), `BSDCert/VerticalSoundness.lean` (`isPrimeNat_sound`, `obstructedLocal_mod_int_sound`, `weierstrass_disc_nonzero_mod`, `ap_provenance_sound`), `BSDCert/StrongBSDStatements.lean` (`cInfFromDisc_sound`, `certV2_provenance_implies_prime_good_red`, anti-vacuity guards, and `9/9` `cInf`-to-`tateDisc` bridge), and `BSDRank2/HeightPositivity.lean` (`precond_height_pos_def`, `valid_height_cert_implies_pos_def`).
  - **Class B (`CI-VERIFIED`, conditional finite table):** `366` unique 5-gate `CoreV2` certificates on individual non-CM $r \ge 2$ curves. **Non-circularity & citation audit (`2026-12-24`):**
    - Earlier drafts used the shorthand `"BCS / Schneider"`; `"BCS"` has been **removed** because `Coates–Liang–Sujatha (2010)` (`arXiv:1005.4206`) applies to **CM** curves, whereas `389a1` and this atlas are **non-CM** ($\mathrm{End}(E) = \mathbb{Z}$).
    - Inferring finiteness of $\mathrm{Sha}[p^\infty]$ from **Schneider (1985)** alone is **circular** (Schneider's $p$-adic BSD formula assumes finiteness of $\mathrm{Sha}[p^\infty]$ and non-degeneracy of $\mathrm{Reg}_p$ a priori). Thus Class B certificates are strictly conditional on non-CM Iwasawa / $p$-adic BSD frameworks (Kato, Skinner–Urban, Perrin-Riou), a priori finiteness of $\mathrm{Sha}[p^\infty]$ and $\mathrm{Reg}_p \ne 0$, and external `PARI/GP` oracle values (`v_p(L_p^(r))`, `v_p(Reg_p)`).
    - **`p = 2` supersingular restriction on `389a1`:** Because $a_2(389\mathrm{a}1) = -2$ ($2 \mid a_2$), $p = 2$ is **supersingular** on `389a1`; ordinary $p$-adic BSD does **not** apply at $p = 2$ (and `checkCertV2` enforces $p \ge 5$).
  - **Class C (`CI-VERIFIED`, finite curve-specific proofs):** `166/166` semantically sound 2-isogeny local obstructions + `100` unique `(curve, q, ap)` Frobenius-trace provenance tuples (`apFromWeierstrass` counts affine $\mathbb{F}_q$-points in Lean `4.36.0`, while global minimality of `(a1..a6)` and conductor `N` come from external `PARI/GP` `ellinit`).
  - **Class D (`CI-VERIFIED`, numerical brackets):** `9` Archimedean Strong BSD integer interval checks (`StrongArchimedeanBSDCAP.lean`). **Exact boundary:** `tateDisc (a1..a6)` over $\mathbb{Z}$ verifies the algebraic discriminant sign (`cInfFromDisc`) and does **not** prove `#π_0(E(ℝ)) = 2` topologically over $\mathbb{R}$, nor global minimality, nor analytic continuation of $L(E, s)$.
  - **Class E (Open Problem):** Isolated in `lean_formalization/OpenConjecture.lean` (excluded from `Audit.lean`).

## 2. How to Verify Everything Locally (5 Separate Lean 4 Checks)
```bash
git clone https://github.com/Musab-Banat/bsd-higher-rank-lean4
cd bsd-higher-rank-lean4
sha256sum -c MANIFEST.sha256
make hygiene
make verify-lean
```
1. **Zero `sorry`:** Checked across all audited modules (`OpenConjecture.lean` is isolated by design).
2. **Zero custom axioms:** `0` in `BSDRank2` and `BSDCert` (`23` explicit Tier-3 axioms for `389a1` documented in `BSD2/Core.lean`).
3. **Standard axioms only:** Strict `{propext, Classical.choice, Quot.sound}` allowlist enforced by `scripts/audit_axioms.py --min-count 666` across **`666/666`** unique `#print axioms` (`373` in `BSDCert/CoreAudit.lean` [Class A] + `293` in `BSDCert/CensusAudit.lean` [Class C], `0` import overlap) and `46` in `BSDCert/Audit.lean`, plus `make hygiene` (`93` strict modules, `0` Tier-3/4 leaks across `192` `BSDRank2` modules, `13/13` selftests; `0 sorryAx`, `0 native_decide`, `0 _native.*`, `0 ofReduceBool`, `0 trustCompiler`).
4. **CI-verified baseline:** `main@268493a` (**`CI #221`**, `2027-01-01`, `Success`, integrating `Wave 85` + `Waves 1–38` [`51a6d22`, `CI #220`] + branch hygiene [`244e77e`]). Run `python3 pre_push_audit.py` for the unified `MANIFEST.sha256` + Layer-1 hygiene + selftest gate.
5. **Semantic match & transparency:** Every claim is machine-indexed in `RESEARCH_CLAIMS.csv` (Classes A–E). Developed and audited with assistance from Google Gemini and Google Antigravity; all formal proofs are checked exclusively by the Lean `4.36.0` kernel.
