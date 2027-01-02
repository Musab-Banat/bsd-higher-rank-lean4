# Branch Audit — `Musab-Banat/bsd-higher-rank-lean4` (2027-01-01)

> **Policy:** No existing branch is deleted or force-pushed without explicit owner approval. This index classifies all remote and local-only branches so contributors and parallel agents know the exact canonical target.

## Canonical / Active Branches

| Branch | Tip Commit | Date | Status & Contents | Recommended Action |
| :--- | :--- | :--- | :--- | :--- |
| `main` | `9bb0af5` *(CI #222 green)* + Phase X | 2027-01-02 | Canonical release line — **Wave 85 + Waves 1–53 simplification + Arabic human guide & referee critique + Family 387 `29/29` stress-test + Phase X `#Sha>1` & `6/6` medium-`p` `p`-adic BSD** (`742` unique `#print axioms` across `CoreAudit` + `CensusAudit`) | Canonical `main` |
| `simplify/waves1-25-rebased-70a5819` | `51a6d22` | 2026-12-29 | Rebased simplification of Waves 1–25 + Waves 26–38 delta (`CI #220` green) | **Merged into `main`** |
| `fix/bsd-hygiene-and-branch-audit` | `244e77e` | 2027-01-01 | Adds `BRANCH_AUDIT.md`, `pre_push_audit.py`, and README sync | **Merged into `main`** |

## OpenAI Family 386 / 387 Research Branches

| Branch | Tip Commit | Location | Contents | Recommended Action |
| :--- | :--- | :--- | :--- | :--- |
| `ag1/openai-bsd-core-distillation` | `d47c89d` | Remote + local | Standalone pure Lean `4.36.0` Core distillation of core mechanisms of OpenAI BSD Families 386 & 387 (`17/17` verified; hardened `23/23` + `22/22` `389a1` knockout on `main`) | **Promoted to `main`** (keep snapshot intact) |
| `ag1/strong-bsd-family387-stress-test` | `14539d0` | Remote + local | 5-battery PARI/GP `2.15.4` stress-test of Family 387 (19 curves `r=0..4`, 5 `U(s)` triples, Gamma-free FE, `NumberFieldBSD`) + pure Lean `4.36.0` Core (upgraded to `29/29` axioms on `main`) | **Promoted to `main`** (keep snapshot intact) |

## Historical Cumulative `ag1/*` Branches (Frozen Snapshots)

Each wave branch below builds on the prior wave; all are superseded in history by `ag1/bsd-wave9-breakthroughs` (`7b96f72`) or `main` (`70a5819`), and should be **tagged (`archive/ag1-*`) only if the owner wishes to prune branch clutter later**:

- `ag1/bsd-wave9-breakthroughs` (`7b96f72`, 2026-12-27) — Rank-12 12-Simplex atlas `{7,11}`, Rank-10/11 `{11}`, Type-I/II anomalous Schur laws.
- `ag1/bsd-wave8-breakthroughs` (`a5b9166`, 2026-12-27) — Universal `p`-saturation detector & Rank-10/11 Simplices.
- `ag1/bsd-wave7-breakthroughs` (`3f0e024`, 2026-12-27) — `p=5` anomalous Rank-3 cap, Rank-8/9 Simplices.
- `ag1/bsd-wave6-breakthroughs` (`8a9cd77`, 2026-12-26) — Universal `ProjectiveSimplexCert r`, Rank-7 Simplex.
- `ag1/bsd-wave5-breakthroughs` (`3660d00`, 2026-12-26) — `(vh, vzQ)` two-regime law, Rank-3 `MTTPadicL3Cert`, Rank-6 Simplex.
- `ag1/bsd-wave4-breakthroughs` (`df530f6`, 2026-12-26) — `26/26` `v_p(det(sv,W))≥3` law, Rank-4 4-Simplex.
- `ag1/bsd-wave3-breakthroughs` (`8ef0c9a`, 2026-12-26) — Unified `22/22` anomalous `W_j` law, Rank-5 `p=11` atlas.
- `ag1/bsd-wave2-breakthroughs` (`0f60bab`, 2026-12-26) — Anomalous `p|h(K)` law, 4 MTT certs, Rank-5 `p=7`.
- `ag1/bsd-nagell-lutz-formal-group` (`5dae9af`, 2026-12-26) — Nov 27 plan completion, 12/12 Rank-2 projective triangles.
- `ag1/bsd-waves50-51` (`173af14`, local only) — Earlier cumulative snapshot prior to `main` Wave 85.
- `ag1/bsd-waves46-48` (`80d1a1c`, local only) — Earlier cumulative snapshot (= old local `main`).

---

**Honesty gate:** **لم أثبت المسألة.**
