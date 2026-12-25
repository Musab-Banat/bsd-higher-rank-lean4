# Peer Review Guide — `bsd-higher-rank-lean4` (`v0.1.0-zenodo`)

## 1. Exact Mathematical Claim vs. Open Problem

- **Open Problem (NOT proved):** The **Strong Birch and Swinnerton-Dyer (BSD) conjecture** — specifically the exact leading-coefficient formula and finiteness/triviality of Sha(E/Q)[p^inf] — remains **open in general** for non-CM elliptic curves of rank r >= 2 over Q.
- **Notice on Weak BSD:** OpenAI Family 386 (Dec 19–20, 2026; 48 export checks by Andrew Sutherland, MIT; Clay Mathematics Institute Dec 23, 2026 update) addresses **Weak BSD** (rank equality ord_{s=1} L(E,s) = rank E(Q)), pending traditional peer review, and explicitly leaves the general **leading-coefficient formula** over Q undetermined.
- **What This Repository Certifies (Strictly Separated in `RESEARCH_CLAIMS.csv`):**
  - **Class A (`CI-VERIFIED`):** Pure-Core Lean 4.36.0 unconditional arithmetic and vertical soundness lemmas (`CoreV2.lean`, `VerticalSoundness.lean`, `StrongBSDStatements.lean` with `tateDisc`, `cInfFromDisc_sound`, and 4-prime `(p, l1, l2, l3)` provenance).
  - **Class B (`CI-VERIFIED`):** `366` unique 5-gate `CoreV2` certificates (`Sha[p^inf] = 0` for individual curves), **conditional on BCS / Schneider** and PARI/GP (`v_p(L_p^(r))`, `v_p(Reg_p)`).
  - **Class C (`CI-VERIFIED`):** `166/166` semantically sound 2-isogeny local descent spaces and `100` unique `(curve, q, ap)` minimal Weierstrass Frobenius-trace provenance tuples (`89 + 16 - 5` overlapping: `m446d1@3,5`, `m709a1@3`, `m997c1@3,5`).
  - **Class D (`CI-VERIFIED`):** Archimedean numerical brackets (`StrongArchimedeanBSDCAP.lean`, where `omLo/omHi` encodes `Omega_E = cInf * omega1`).
  - **Class E (OPEN):** `OpenConjecture.lean` isolates the open Strong BSD boundary (`sorry`) and is excluded from `Audit.lean`.

## 2. Transparent AI Disclosure

This repository was developed and audited with assistance from **Google Gemini** and **Google Antigravity**. All formal claims are validated strictly by the Lean `4.36.0` kernel in GitHub Actions CI, never by unverified LLM output.

## 3. Reproducibility & Verification Commands

Toolchain: `leanprover/lean4:v4.36.0` (zero Mathlib imports in `BSDCert/*` pure core).

- Full fast verification gate: `bash scripts/verify_fast.sh`
- Direct Lean build: `cd lean_formalization && lake build`
- Strict axiom whitelist `{propext, Classical.choice, Quot.sound}`: `python3 scripts/audit_axioms.py`
- Integrity check: `sha256sum -c MANIFEST.sha256`

Forbidden constructs enforced across audited files: `sorry`, `admit`, `sorryAx`, `native_decide`, `bv_decide`, `_native.*`, `ofReduceBool`, `trustCompiler`, `unsafe`, `partial`, `implemented_by`, `by_contra`.

## 4. Requested Independent Review Scope (`v0.1.0-zenodo`)

External reviewers are specifically asked to inspect:
1. **`lean_formalization/BSDCert/StrongBSDStatements.lean`**: correctness of `tateDisc w` from `(a1..a6)`, `cInfFromDisc_sound`, `StrongBSDLeadingCoeffHolds`, 4-prime `CertV2ProvenanceValid`, and anti-vacuity guards.
2. **`lean_formalization/BSDCert/WeierstrassProvenanceWave12_17.lean`**: independent check of the 24 minimal Weierstrass models and 89 tuples (totaling **100 unique tuples** with Waves 8/11).
3. **`RESEARCH_CLAIMS.csv`**: Class A–E separation and external TCB boundaries.
