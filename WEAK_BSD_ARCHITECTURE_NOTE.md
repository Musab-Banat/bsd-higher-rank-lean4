# Weak BSD vs. Strong BSD: Architecture & Open Boundary Note (Dec 2026)

> **Honesty Gate:** «لم أثبت المسألة» — This repository does **not** prove the general **Strong Birch and Swinnerton-Dyer (BSD) leading-coefficient formula** for arbitrary non-CM elliptic curves of rank `r >= 2` over `Q`. External machine-checked claims (OpenAI Families 386 & 387) remain **un-refereed** and pending human peer review and Clay Mathematics Institute adjudication.

## 1. Current Verified Landscape (as of Dec 29, 2026)

| Problem / Axis | Status (Dec 29, 2026) | Primary Sources |
| :--- | :--- | :--- |
| **Weak BSD over Q** (`rank E(Q) = ord_{s=1} L(E,s)`) | Claimed & Lean-exported (OpenAI Family 386, 896 pp., Dec 19, 2026); `48/48` export checks by Andrew Sutherland (MIT, updated Dec 24, 2026); **un-refereed** and listed **Unsolved** by Clay Mathematics Institute (Dec 23, 2026 update). | `openai/math` Family 386; `math.mit.edu/~drew/openai-bsd/`; CMI News (Dec 23, 2026). |
| **Finiteness of `Sha(A/K)`** | Claimed in companion 606 pp. Family 386 preprint (Dec 19, 2026); pending human peer review. | `openai/math` Family 386. |
| **Full BSD over global function fields** | Claimed via 79 pp. Tate conjecture for divisors preprint (Family 386) and included in Family 387 (`FCStrongBSD`); pending human peer review. | `openai/math` Families 386 & 387. |
| **Strong BSD leading coefficient over Q & number fields (`r >= 2`, non-CM)** | **Un-refereed / Open for human adjudication.** Family 386 explicitly omitted `c_r`; Family 387 (Dec 25, 2026, incl. `NumberFieldBSD.lean`) reached `88/88` automated Lean `v4.34.1` export checks on Andrew Sutherland's MIT `full-bsd` dashboard (`2026-12-29 06:46 UTC`: `2` challenges on the published commit `0364b3e06d1c`, `9` with two author patches applied). Machine checking verifies formal kernel derivation under `{propext, Classical.choice, Quot.sound}` but does **not** constitute human peer review or Clay Prize adjudication. | `openai/math` (`0364b3e06d1c`); `math.mit.edu/~drew/full-bsd/`; this repository (`RESEARCH_CLAIMS.csv`, Class E). |

## 2. Structural Contrast: Classical (`r <= 1`) vs. OpenAI Families 386/387 vs. This Laboratory

1. **Classical Gross–Zagier–Kolyvagin (`r in {0, 1}`):**
   - Constructs Heegner points on modular parametrizations `X_0(N) -> E` to prove `ord_{s=1} L(E,s) <= 1` implies `rank E(Q) = ord_{s=1} L(E,s)` and finiteness of `Sha(E/Q)`.
   - Breaks down at `r >= 2` because Heegner points become torsion when `L'(E, 1) = 0`.
2. **OpenAI Families 386 & 387 (Dec 19–29, 2026):**
   - Family 386 (Weak BSD, 896 pp.) departs from Heegner points and classical Iwasawa theory via an elliptic-curve RH companion paper and separate upper/lower rank bounds; it did not determine `c_r`.
   - Family 387 (Dec 25, 2026) extends the Lean formalization to Strong BSD (`StrongBSD`, `FCStrongBSD`, `NumberFieldBSD`) and passed `88/88` automated export checks at MIT (`2026-12-29 06:46 UTC`, requiring two author export patches on 9 challenges).
   - As the Clay Mathematics Institute emphasized on Dec 23, 2026: *"The journey from these announcements to the required state of rigorous human understanding will undoubtedly be arduous."*
   - Standalone elementary distillations of core finite-dimensional/arithmetic mechanisms from Families 386 & 387 are formalized in pure Lean 4.36.0 Core (zero Mathlib) in `lean_formalization/BSDRank2/OpenAIBSDCoreDistillation.lean` (wired into `BSDCert/CoreAudit.lean`).
3. **Strict Layer Separation in `bsd-higher-rank-lean4` (`CI #218` on `main`; `CI #220` on `simplify/waves1-25-rebased-70a5819`):**
   - Our repository strictly separates every verified layer in `RESEARCH_CLAIMS.csv` (Classes **A–E**, `47/48 CI-VERIFIED` + `1/48` isolated open boundary) and splits the audit entrypoints into `BSDCert/CoreAudit.lean` (Class A, `373` unique `#print axioms`) and `BSDCert/CensusAudit.lean` (Class C, `293` unique `#print axioms`, `0` import overlap, `666/666` total):
     - **Class A (`CI-VERIFIED`):** Unconditional pure-Core Lean 4.36.0 theorems (`CoreV2`, `VerticalSoundness`, `StrongBSDStatements`, universal Velu/Gram/Anomalous-block lemmas, and `OpenAIBSDCoreDistillation`).
     - **Class B (`CI-VERIFIED`):** Individual 5-gate p-adic certificates for `Sha[p^inf] = 0` (conditional on non-CM Iwasawa/p-adic BSD frameworks, a priori `Sha` finiteness & `Reg_p != 0`, and PARI/GP).
     - **Class C (`CI-VERIFIED`):** Finite 2-isogeny local obstructions, minimal Weierstrass `(curve, q, ap)` provenance tuples, and finite census batches.
     - **Class D (`CI-VERIFIED`):** Archimedean numerical brackets (`StrongArchimedeanBSDCAP.lean` and Waves 41–80, where `omLo/omHi` encodes `Omega_E = c_inf * omega_1`).
     - **Class E (OPEN):** General Strong BSD over `Q` for non-CM `r >= 2` (`OpenConjecture.lean`, strictly isolated from `BSDRank2`, `CoreAudit`, `CensusAudit`, and `Audit.lean`).
