# Weak BSD vs. Strong BSD: Architecture & Open Boundary Note (Dec 2026)

> **Honesty Gate:** «لم أثبت المسألة» — Neither this repository nor the December 2026 Weak BSD preprints resolve the **Strong Birch and Swinnerton-Dyer (BSD) leading-coefficient formula** for general non-CM elliptic curves of rank r >= 2 over Q.

## 1. Current Verified Landscape (as of Dec 25, 2026)

| Problem / Axis | Status (Dec 25, 2026) | Primary Sources |
| :--- | :--- | :--- |
| **Weak BSD over Q** (rank E(Q) = ord_{s=1} L(E,s)) | Claimed & Lean-exported (OpenAI Family 386, 896 pp., Dec 19, 2026); 48/48 export checks by Andrew Sutherland (MIT, updated Dec 24, 2026); **un-refereed** and listed **Unsolved** by Clay Mathematics Institute (Dec 23, 2026 update). | `openai/math` Family 386; `math.mit.edu/~drew/openai-bsd/`; CMI News (Dec 23, 2026). |
| **Finiteness of Sha(A/K)** | Claimed in companion 606 pp. Family 386 preprint (Dec 19, 2026); pending human peer review. | `openai/math` Family 386. |
| **Full BSD over global function fields** | Claimed via 79 pp. Tate conjecture for divisors preprint; Lean scope covers smooth projective schemes of dimension <= 2 over finite fields. | `openai/math` Family 386. |
| **Strong BSD leading coefficient over Q (r >= 2, non-CM)** | **OPEN IN GENERAL.** Family 386 explicitly states: *"We do not determine c_r in general."* (Oct 7, 2026 paper covered Selmer coranks 0, 1 only.) | `openai/math` (Oct 7 & Dec 19, 2026); this repository (`RESEARCH_CLAIMS.csv`, Class E). |

## 2. Structural Contrast: Classical (r <= 1) vs. Family 386 Weak BSD vs. Strong BSD

1. **Classical Gross–Zagier–Kolyvagin (r in {0, 1}):**
   - Constructs Heegner points on modular parametrizations X_0(N) -> E to prove ord_{s=1} L(E,s) <= 1 implies rank E(Q) = ord_{s=1} L(E,s) and finiteness of Sha(E/Q).
   - Breaks down at r >= 2 because Heegner points become torsion when L'(E, 1) = 0.
2. **OpenAI Family 386 Architecture (Weak BSD, all r >= 0):**
   - As noted in early mathematical commentary (including William Stein), the 896-page argument departs from Gross–Zagier, Kolyvagin Euler systems, and classical Iwasawa theory: it pairs an elliptic-curve Riemann Hypothesis companion paper (988 pp.) to control prime-by-prime counts with separate upper-bound (rank <= r_an) and lower-bound (existence of enough independent rational points) arguments.
   - **Crucial Limitation:** Even if human refereeing validates the entire 896-page argument, it determines **only the order of vanishing r**, NOT the exact leading Taylor coefficient c_r = L^(r)(E,1)/r! or the exact order |Sha(E/Q)[p^inf]|.
   - As the Clay Mathematics Institute emphasized on Dec 23, 2026: *"The journey from these announcements to the required state of rigorous human understanding will undoubtedly be arduous."*
3. **Strong BSD Over Q (Target of `bsd-higher-rank-lean4`):**
   - Requires pinning down the exact arithmetic product `L^(r)(E,1)/r! = |Sha(E/Q)| * Omega_E * R_E * prod(c_p) / |E(Q)_tors|^2`, with `Omega_E = c_inf * omega_1` and `c_inf = 2 <-> Delta(E) > 0`.
   - Our repository strictly separates every verified layer in `RESEARCH_CLAIMS.csv` (Classes **A–E**):
     - **Class A (`CI-VERIFIED`, `CI #130`):** Unconditional pure-Core Lean 4.36.0 lemmas (`CoreV2`, `VerticalSoundness`, `StrongBSDStatements` including `tateDisc`, `cInfFromDisc_sound`, and 4-prime `(p, l1, l2, l3)` provenance).
     - **Class B (`CI-VERIFIED`):** `366` individual 5-gate p-adic certificates for `Sha[p^inf] = 0` (conditional on BCS/Schneider and PARI/GP).
     - **Class C (`CI-VERIFIED`):** `166/166` finite 2-isogeny local obstructions and `100` unique Weierstrass `(curve, q, ap)` provenance tuples (`89 + 16 - 5` overlapping).
     - **Class D (`CI-VERIFIED`):** Archimedean numerical brackets (`StrongArchimedeanBSDCAP.lean`, where `omLo/omHi` encodes `Omega_E = c_inf * omega_1`).
     - **Class E (OPEN):** General Strong BSD over Q for non-CM r >= 2 (`OpenConjecture.lean`, isolated from `Audit.lean`).
