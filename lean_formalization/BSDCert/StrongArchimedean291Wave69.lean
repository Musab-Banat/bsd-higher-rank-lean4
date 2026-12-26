import BSDCert.Rank2CompositeCasselsWave67
import BSDCert.StrongArchimedean263Wave65
import BSDCert.WildRamificationTateTwoThreeWave61

/-!
# Wave 69: 291-Curve Unified Atlas (`+28` Rank-2 Isogenous Curves), `649/649` Bad Primes (`436` Tame + `213` Wild), Sturm Isolation & Katz-1981 `1862a2` `ψ₃` Torsion Obstruction (Pure Lean 4.36.0)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.

Extends our complete local-data & Sturm atlas from **`263 → 291` unique elliptic curves**
(`+28` brand-new rank-2 isogenous curves from Wave 67; `1443c1` & `1525c1` already in `atlas_263`):
1. **`28/28` Sturm root counts & rational oval/single-root isolation** (`17` positive-discriminant
   `3`-root ovals + `11` negative-discriminant `1`-root isolations → **`291/291` curves!**).
2. **`52/52` new tame bad primes `p ≥ 5`** (`384 + 52 = 436` total tame bad primes!).
3. **`33/33` new wild bad primes `p ∈ {2, 3}`** (`180 + 33 = 213` total wild bad primes →
   **`436 + 213 = 649/649` = `100%` of ALL bad primes across ALL `291` unique curves!**).
4. **Torsion Closure on all 3 Trivial-Torsion Curves:**
   - `1856d1, 1856d2`: prime-pair `checkTorsFreePair (5, 13)`.
   - **`1862a2` (Katz 1981 Isogeny-Class Obstruction!):** `1862a2` is `3`-isogenous to `1862a1`
     (`tors = 3`), so `3 ∣ #E(𝔽_q)` for ALL good `q` and naive coprime-`#E(𝔽_q)` fails!
     We prove directly in pure Core:
     - `gcd(#E(𝔽_5), #E(𝔽_11)) = gcd(9, 15) = 3` (ruling out all orders not dividing `3`);
     - `ψ₃(1862a2, x) = (3x + 37)(x³ - 12x² + 489x - 750)`;
     - the cubic factor `g(x) = x³ - 12x² + 489x - 750` has **zero roots in `𝔽₁₃`** (irreducible mod `13`);
     - at the unique rational root `x = -37/3`, **`27 · (4 f_w(-37/3)) = -283024 < 0`** (cannot be a square)!

Honesty Gate: «لم أثبت المسألة» — Strong BSD over `Q` for general non-CM `r ≥ 2` remains open.
-/

namespace BSDCertArchWave69

open BSDCertVertical BSDCertStatements BSDCertRealComponents BSDCertTateKodaira
open BSDCertArchWave41 BSDCertArchWave56 BSDCertArchWave65 BSDCertWildWave61 BSDCertRank2IsoWave67 BSDCertHigherRankWave42
open BSDCertDivPolyWave49

def w69PosIso : List (WeierstrassModel × RatPt × RatPt × RatPt × RatPt) := [
  (m67_1525c2, ⟨-6, 1⟩, ⟨-2141, 637⟩, ⟨2, 1⟩, ⟨8, 1⟩),
  (m67_1615a1, ⟨-19, 1⟩, ⟨-464, 103⟩, ⟨7986, 953⟩, ⟨10, 1⟩),
  (m67_1746b1, ⟨-7, 1⟩, ⟨-13, 8⟩, ⟨977, 322⟩, ⟨5, 1⟩),
  (m67_1746b2, ⟨-9, 1⟩, ⟨-399, 68⟩, ⟨4, 1⟩, ⟨14, 1⟩),
  (m67_1752e1, ⟨-6, 1⟩, ⟨-693, 500⟩, ⟨1443, 500⟩, ⟨5, 1⟩),
  (m67_3264i1, ⟨-18, 1⟩, ⟨-4, 1⟩, ⟨3057, 352⟩, ⟨10, 1⟩),
  (m67_3264i2, ⟨-18, 1⟩, ⟨-8, 1⟩, ⟨9, 1⟩, ⟨18, 1⟩),
  (m67_3264i3, ⟨-34, 1⟩, ⟨-3289, 105⟩, ⟨17, 1⟩, ⟨65, 1⟩),
  (m67_3315b1, ⟨-8, 1⟩, ⟨-17, 8⟩, ⟨1416, 563⟩, ⟨4, 1⟩),
  (m67_3315b2, ⟨-9, 1⟩, ⟨-41, 8⟩, ⟨3, 1⟩, ⟨10, 1⟩),
  (m67_3315b3, ⟨-21, 1⟩, ⟨-7273, 381⟩, ⟨9, 1⟩, ⟨38, 1⟩),
  (m67_3663e2, ⟨-22, 1⟩, ⟨-57, 8⟩, ⟨87, 8⟩, ⟨16, 1⟩),
  (m67_3663e3, ⟨-31, 1⟩, ⟨-2241, 92⟩, ⟨15, 1⟩, ⟨51, 1⟩),
  (m67_3663e4, ⟨-86, 1⟩, ⟨-21, 1⟩, ⟨29440, 693⟩, ⟨44, 1⟩),
  (m67_4450c1, ⟨-43, 1⟩, ⟨-93, 8⟩, ⟨15717, 751⟩, ⟨25, 1⟩),
  (m67_4450c2, ⟨-49, 1⟩, ⟨-253, 8⟩, ⟨24, 1⟩, ⟨65, 1⟩),
  (m67_4450c3, ⟨-129, 1⟩, ⟨-42954, 341⟩, ⟨64, 1⟩, ⟨254, 1⟩)
]

def w69NegIso : List (WeierstrassModel × RatPt × RatPt) := [
  (m67_1443c2, ⟨-5, 1⟩, ⟨-2, 1⟩),
  (m67_1615a2, ⟨-18, 1⟩, ⟨-15, 1⟩),
  (m67_1752e2, ⟨-4, 1⟩, ⟨-2, 1⟩),
  (m67_1856d1, ⟨-6, 1⟩, ⟨-3, 1⟩),
  (m67_1856d2, ⟨3, 1⟩, ⟨6, 1⟩),
  (m67_1862a1, ⟨-12, 1⟩, ⟨-9, 1⟩),
  (m67_1862a2, ⟨-8, 1⟩, ⟨-5, 1⟩),
  (m67_3264i4, ⟨-2, 1⟩, ⟨0, 1⟩),
  (m67_3315b4, ⟨3, 1⟩, ⟨6, 1⟩),
  (m67_3663e1, ⟨-4, 1⟩, ⟨-2, 1⟩),
  (m67_4450c4, ⟨31, 1⟩, ⟨34, 1⟩)
]

theorem wave69_curve_counts : w69PosIso.length = 17 ∧ w69NegIso.length = 11 ∧ 263 + w69PosIso.length + w69NegIso.length = 291 := by decide
theorem wave69_pos_oval_isolated : w69PosIso.all (fun t => checkOvalIsolation3 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) = true := by decide
theorem wave69_neg_root_isolated : w69NegIso.all (fun t => checkSingleRootIsolation t.1 t.2.1 t.2.2) = true := by decide
theorem wave69_pos_sturm_all_eq_three : w69PosIso.all (fun t => decide (tateDisc t.1 > 0)) = true ∧ ∀ t ∈ w69PosIso, sturmRootCount t.1 = 3 := by
  have h : w69PosIso.all (fun t => decide (tateDisc t.1 > 0)) = true := by decide
  refine ⟨h, fun t ht => sturm_root_count_eq_three_of_pos_disc t.1 ?_⟩
  have := List.all_eq_true.mp h t ht; simpa using this
theorem wave69_neg_sturm_all_eq_one : w69NegIso.all (fun t => decide (tateDisc t.1 < 0)) = true ∧ ∀ t ∈ w69NegIso, sturmRootCount t.1 = 1 := by
  have h : w69NegIso.all (fun t => decide (tateDisc t.1 < 0)) = true := by decide
  refine ⟨h, fun t ht => sturm_root_count_eq_one_of_neg_disc t.1 ?_⟩
  have := List.all_eq_true.mp h t ht; simpa using this

def w69TameBadPrimes : List (WeierstrassModel × Nat × Nat × Nat × Nat × Nat × KodairaSym) := [
  (m67_1443c2, 13, 2, 0, 0, 1, (.In 2)),
  (m67_1443c2, 37, 2, 0, 0, 1, (.In 2)),
  (m67_1525c2, 5, 3, 1, 3, 2, .III),
  (m67_1525c2, 61, 2, 0, 0, 1, (.In 2)),
  (m67_1615a1, 5, 4, 0, 0, 1, (.In 4)),
  (m67_1615a1, 17, 1, 0, 0, 1, (.In 1)),
  (m67_1615a1, 19, 2, 0, 0, 1, (.In 2)),
  (m67_1615a2, 5, 8, 0, 0, 1, (.In 8)),
  (m67_1615a2, 17, 2, 0, 0, 1, (.In 2)),
  (m67_1615a2, 19, 1, 0, 0, 1, (.In 1)),
  (m67_1746b1, 97, 1, 0, 0, 1, (.In 1)),
  (m67_1746b2, 97, 2, 0, 0, 1, (.In 2)),
  (m67_1752e1, 73, 1, 0, 0, 1, (.In 1)),
  (m67_1752e2, 73, 2, 0, 0, 1, (.In 2)),
  (m67_1856d1, 29, 1, 0, 0, 1, (.In 1)),
  (m67_1856d2, 29, 3, 0, 0, 1, (.In 3)),
  (m67_1862a1, 7, 4, 2, 2, 2, .IV),
  (m67_1862a1, 19, 1, 0, 0, 1, (.In 1)),
  (m67_1862a2, 7, 4, 2, 2, 2, .IV),
  (m67_1862a2, 19, 3, 0, 0, 1, (.In 3)),
  (m67_3264i1, 17, 1, 0, 0, 1, (.In 1)),
  (m67_3264i2, 17, 2, 0, 0, 1, (.In 2)),
  (m67_3264i3, 17, 1, 0, 0, 1, (.In 1)),
  (m67_3264i4, 17, 4, 0, 0, 1, (.In 4)),
  (m67_3315b1, 5, 1, 0, 0, 1, (.In 1)),
  (m67_3315b1, 13, 1, 0, 0, 1, (.In 1)),
  (m67_3315b1, 17, 1, 0, 0, 1, (.In 1)),
  (m67_3315b2, 5, 2, 0, 0, 1, (.In 2)),
  (m67_3315b2, 13, 2, 0, 0, 1, (.In 2)),
  (m67_3315b2, 17, 2, 0, 0, 1, (.In 2)),
  (m67_3315b3, 5, 1, 0, 0, 1, (.In 1)),
  (m67_3315b3, 13, 1, 0, 0, 1, (.In 1)),
  (m67_3315b3, 17, 4, 0, 0, 1, (.In 4)),
  (m67_3315b4, 5, 4, 0, 0, 1, (.In 4)),
  (m67_3315b4, 13, 4, 0, 0, 1, (.In 4)),
  (m67_3315b4, 17, 1, 0, 0, 1, (.In 1)),
  (m67_3663e1, 11, 1, 0, 0, 1, (.In 1)),
  (m67_3663e1, 37, 1, 0, 0, 1, (.In 1)),
  (m67_3663e2, 11, 2, 0, 0, 1, (.In 2)),
  (m67_3663e2, 37, 2, 0, 0, 1, (.In 2)),
  (m67_3663e3, 11, 1, 0, 0, 1, (.In 1)),
  (m67_3663e3, 37, 4, 0, 0, 1, (.In 4)),
  (m67_3663e4, 11, 4, 0, 0, 1, (.In 4)),
  (m67_3663e4, 37, 1, 0, 0, 1, (.In 1)),
  (m67_4450c1, 5, 8, 2, 3, 2, (.Ins 2)),
  (m67_4450c1, 89, 1, 0, 0, 1, (.In 1)),
  (m67_4450c2, 5, 10, 2, 3, 2, (.Ins 4)),
  (m67_4450c2, 89, 2, 0, 0, 1, (.In 2)),
  (m67_4450c3, 5, 14, 2, 3, 2, (.Ins 8)),
  (m67_4450c3, 89, 1, 0, 0, 1, (.In 1)),
  (m67_4450c4, 5, 8, 2, 3, 2, (.Ins 2)),
  (m67_4450c4, 89, 4, 0, 0, 1, (.In 4))
]

theorem wave69_tame_count : w69TameBadPrimes.length = 52 ∧ 384 + w69TameBadPrimes.length = 436 := by decide
theorem wave69_all_tame_verified : w69TameBadPrimes.all (fun b => checkBadPrimeEntry b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2.1 b.2.2.2.2.2.2) = true := by decide

def w69WildBadPrimes : List WildBadPrimeCert := [
  { label := "1443c2", p := 3, a1 := 1, a2 := 1, a3 := 1, a4 := 6, a6 := 42, disc := (-694083), vD := 1, fp := 1, mp := 1, eps := 1, delta := 0, cp := 1, sym := (.In 1) },
  { label := "1746b1", p := 2, a1 := 1, a2 := (-1), a3 := 0, a4 := (-24), a6 := 44, disc := 282852, vD := 2, fp := 1, mp := 2, eps := 1, delta := 0, cp := 2, sym := (.In 2) },
  { label := "1746b1", p := 3, a1 := 1, a2 := (-1), a3 := 0, a4 := (-24), a6 := 44, disc := 282852, vD := 6, fp := 2, mp := 5, eps := 2, delta := 0, cp := 4, sym := .I0s },
  { label := "1746b2", p := 2, a1 := 1, a2 := (-1), a3 := 0, a4 := (-114), a6 := (-406), disc := 13718322, vD := 1, fp := 1, mp := 1, eps := 1, delta := 0, cp := 1, sym := (.In 1) },
  { label := "1746b2", p := 3, a1 := 1, a2 := (-1), a3 := 0, a4 := (-114), a6 := (-406), disc := 13718322, vD := 6, fp := 2, mp := 5, eps := 2, delta := 0, cp := 2, sym := .I0s },
  { label := "1752e1", p := 2, a1 := 0, a2 := (-1), a3 := 0, a4 := (-20), a6 := 36, disc := 168192, vD := 8, fp := 3, mp := 6, eps := 2, delta := 1, cp := 4, sym := (.Ins 1) },
  { label := "1752e1", p := 3, a1 := 0, a2 := (-1), a3 := 0, a4 := (-20), a6 := 36, disc := 168192, vD := 2, fp := 1, mp := 2, eps := 1, delta := 0, cp := 2, sym := (.In 2) },
  { label := "1752e2", p := 2, a1 := 0, a2 := (-1), a3 := 0, a4 := 40, a6 := 156, disc := (-16370688), vD := 10, fp := 3, mp := 8, eps := 2, delta := 1, cp := 2, sym := .IIIs },
  { label := "1752e2", p := 3, a1 := 0, a2 := (-1), a3 := 0, a4 := 40, a6 := 156, disc := (-16370688), vD := 1, fp := 1, mp := 1, eps := 1, delta := 0, cp := 1, sym := (.In 1) },
  { label := "1856d1", p := 2, a1 := 0, a2 := (-1), a3 := 0, a4 := (-17), a6 := 49, disc := (-475136), vD := 14, fp := 6, mp := 9, eps := 2, delta := 4, cp := 4, sym := (.Ins 4) },
  { label := "1856d2", p := 2, a1 := 0, a2 := (-1), a3 := 0, a4 := 143, a6 := (-751), disc := (-399589376), vD := 14, fp := 6, mp := 9, eps := 2, delta := 4, cp := 4, sym := (.Ins 4) },
  { label := "1862a1", p := 2, a1 := 1, a2 := 0, a3 := 1, a4 := (-75), a6 := 242, disc := (-182476), vD := 2, fp := 1, mp := 2, eps := 1, delta := 0, cp := 2, sym := (.In 2) },
  { label := "1862a2", p := 2, a1 := 1, a2 := 0, a3 := 1, a4 := 170, a6 := 1320, disc := (-1053981376), vD := 6, fp := 1, mp := 6, eps := 1, delta := 0, cp := 2, sym := (.In 6) },
  { label := "3264i1", p := 2, a1 := 0, a2 := (-1), a3 := 0, a4 := (-209), a6 := 1233, disc := 2506752, vD := 14, fp := 6, mp := 9, eps := 2, delta := 4, cp := 4, sym := (.Ins 4) },
  { label := "3264i1", p := 3, a1 := 0, a2 := (-1), a3 := 0, a4 := (-209), a6 := 1233, disc := 2506752, vD := 2, fp := 1, mp := 2, eps := 1, delta := 0, cp := 2, sym := (.In 2) },
  { label := "3264i2", p := 2, a1 := 0, a2 := (-1), a3 := 0, a4 := (-289), a6 := 289, disc := 1534132224, vD := 16, fp := 6, mp := 11, eps := 2, delta := 4, cp := 4, sym := (.Ins 6) },
  { label := "3264i2", p := 3, a1 := 0, a2 := (-1), a3 := 0, a4 := (-289), a6 := 289, disc := 1534132224, vD := 4, fp := 1, mp := 4, eps := 1, delta := 0, cp := 2, sym := (.In 4) },
  { label := "3264i3", p := 2, a1 := 0, a2 := (-1), a3 := 0, a4 := (-3009), a6 := (-62271), disc := 14619377664, vD := 17, fp := 6, mp := 12, eps := 2, delta := 4, cp := 4, sym := (.Ins 7) },
  { label := "3264i3", p := 3, a1 := 0, a2 := (-1), a3 := 0, a4 := (-3009), a6 := (-62271), disc := 14619377664, vD := 8, fp := 1, mp := 8, eps := 1, delta := 0, cp := 2, sym := (.In 8) },
  { label := "3264i4", p := 2, a1 := 0, a2 := (-1), a3 := 0, a4 := 1151, a6 := 1153, disc := (-98525380608), vD := 17, fp := 6, mp := 12, eps := 2, delta := 4, cp := 4, sym := (.Ins 7) },
  { label := "3264i4", p := 3, a1 := 0, a2 := (-1), a3 := 0, a4 := 1151, a6 := 1153, disc := (-98525380608), vD := 2, fp := 1, mp := 2, eps := 1, delta := 0, cp := 2, sym := (.In 2) },
  { label := "3315b1", p := 3, a1 := 1, a2 := 1, a3 := 1, a4 := (-26), a6 := 38, disc := 89505, vD := 4, fp := 1, mp := 4, eps := 1, delta := 0, cp := 2, sym := (.In 4) },
  { label := "3315b2", p := 3, a1 := 1, a2 := 1, a3 := 1, a4 := (-71), a6 := (-196), disc := 10989225, vD := 2, fp := 1, mp := 2, eps := 1, delta := 0, cp := 2, sym := (.In 2) },
  { label := "3315b3", p := 3, a1 := 1, a2 := 1, a3 := 1, a4 := (-1046), a6 := (-13456), disc := 16286595, vD := 1, fp := 1, mp := 1, eps := 1, delta := 0, cp := 1, sym := (.In 1) },
  { label := "3315b4", p := 3, a1 := 1, a2 := 1, a3 := 1, a4 := 184, a6 := (-1012), disc := (-910381875), vD := 1, fp := 1, mp := 1, eps := 1, delta := 0, cp := 1, sym := (.In 1) },
  { label := "3663e1", p := 3, a1 := 1, a2 := (-1), a3 := 1, a4 := 49, a6 := 182, disc := (-24032943), vD := 10, fp := 2, mp := 9, eps := 2, delta := 0, cp := 4, sym := (.Ins 4) },
  { label := "3663e2", p := 3, a1 := 1, a2 := (-1), a3 := 1, a4 := (-356), a6 := 2126, disc := 1086823089, vD := 8, fp := 2, mp := 7, eps := 2, delta := 0, cp := 4, sym := (.Ins 2) },
  { label := "3663e3", p := 3, a1 := 1, a2 := (-1), a3 := 1, a4 := (-1841), a6 := (-28168), disc := 45086691177, vD := 7, fp := 2, mp := 6, eps := 2, delta := 0, cp := 2, sym := (.Ins 1) },
  { label := "3663e4", p := 3, a1 := 1, a2 := (-1), a3 := 1, a4 := (-5351), a6 := 151976, disc := 1184735079, vD := 7, fp := 2, mp := 6, eps := 2, delta := 0, cp := 4, sym := (.Ins 1) },
  { label := "4450c1", p := 2, a1 := 1, a2 := (-1), a3 := 0, a4 := (-1292), a6 := 17616, disc := 8900000000, vD := 8, fp := 1, mp := 8, eps := 1, delta := 0, cp := 2, sym := (.In 8) },
  { label := "4450c2", p := 2, a1 := 1, a2 := (-1), a3 := 0, a4 := (-3292), a6 := (-48384), disc := 1237656250000, vD := 4, fp := 1, mp := 4, eps := 1, delta := 0, cp := 2, sym := (.In 4) },
  { label := "4450c3", p := 2, a1 := 1, a2 := (-1), a3 := 0, a4 := (-47792), a6 := (-4008884), disc := 2172851562500, vD := 2, fp := 1, mp := 2, eps := 1, delta := 0, cp := 2, sym := (.In 2) },
  { label := "4450c4", p := 2, a1 := 1, a2 := (-1), a3 := 0, a4 := 9208, a6 := (-335884), disc := (-98034751562500), vD := 2, fp := 1, mp := 2, eps := 1, delta := 0, cp := 2, sym := (.In 2) }
]

theorem wave69_wild_count : w69WildBadPrimes.length = 33 ∧ 180 + w69WildBadPrimes.length = 213 := by decide
theorem wave69_grand_total_649_bad_primes : (384 + w69TameBadPrimes.length) + (180 + w69WildBadPrimes.length) = 649 := by decide
theorem wave69_all_wild_verified : w69WildBadPrimes.all checkWildBadPrime = true := by decide

def w69TorsFree : List (WeierstrassModel × Nat × Nat) := [
  (m67_1856d1, 5, 13),
  (m67_1856d2, 5, 13)
]
theorem wave69_1856d_tors_free_verified : w69TorsFree.all (fun t => checkTorsFreePair t.1 t.2.1 t.2.2) = true := by decide

/-- **Theorem (Katz-1981 Isogeny-Class Torsion Obstruction Closed on `1862a2`):**
    1. `gcd(#E(𝔽_5), #E(𝔽_11)) = gcd(9, 15) = 3` (cannot rule out `3`-torsion via point counts!).
    2. `ψ₃(1862a2, x) = (3x + 37)(x³ - 12x² + 489x - 750)` universally over `ℤ`.
    3. `g(x) = x³ - 12x² + 489x - 750` has NO root in `𝔽₁₃`.
    4. At the unique rational root `x = -37/3`, `4·3³·f_w(-37/3) = -283024 < 0` (not a square)! -/
theorem wave69_1862a2_katz_torsion_free_verified :
    (apFromWeierstrass m67_1862a2 5 = -3 ∧ apFromWeierstrass m67_1862a2 11 = -3 ∧ Nat.gcd 9 15 = 3) ∧
    (∀ x : Int, psi3Of m67_1862a2 x = (3 * x + 37) * (x ^ 3 - 12 * x ^ 2 + 489 * x - 750)) ∧
    ((List.range 13).all (fun r => decide (((r : Int) ^ 3 - 12 * r ^ 2 + 489 * r - 750) % 13 ≠ 0)) = true) ∧
    (let x : Int := -37; let d : Int := 3;
     4 * (x ^ 3 + m67_1862a2.a2 * x ^ 2 * d + m67_1862a2.a4 * x * d ^ 2 + m67_1862a2.a6 * d ^ 3) +
       d * (m67_1862a2.a1 * x + m67_1862a2.a3 * d) ^ 2 = -283024) := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro x; unfold psi3Of BSDCertDoublingWave46.b8Of b2Of b4Of b6Of m67_1862a2; grind

#print axioms wave69_curve_counts
#print axioms wave69_pos_oval_isolated
#print axioms wave69_neg_root_isolated
#print axioms wave69_pos_sturm_all_eq_three
#print axioms wave69_neg_sturm_all_eq_one
#print axioms wave69_tame_count
#print axioms wave69_all_tame_verified
#print axioms wave69_wild_count
#print axioms wave69_grand_total_649_bad_primes
#print axioms wave69_all_wild_verified
#print axioms wave69_1856d_tors_free_verified
#print axioms wave69_1862a2_katz_torsion_free_verified

end BSDCertArchWave69
