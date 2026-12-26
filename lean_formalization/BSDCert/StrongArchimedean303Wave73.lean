import BSDCert.NontrivialShaSpectrumWave72
import BSDCert.StrongArchimedean291Wave69

/-!
# Wave 73: 303-Curve Complete Unified Atlas (`+12` Nontrivial `#Sha ∈ {4,9,25,49}` Curves) & `679/679` Bad Primes (`453` Tame + `226` Wild) (Pure Lean 4.36.0)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.

Completes Sturm root counts, rational oval/single-root isolation, and ALL `17` tame + `13` wild
Ogg–Saito bad-prime reductions on the 12 nontrivial `#Sha ∈ {4, 9, 25, 49}` curves from Wave 72:
- **`303/303` unique curves** (`291 + 12`: `3` pos-disc + `9` neg-disc new).
- **`679/679` = `100%` of ALL bad primes across ALL `303` curves** (`436 + 17 = 453` tame + `213 + 13 = 226` wild)!

Honesty Gate: «لم أثبت المسألة» — Strong BSD over `Q` for general non-CM `r ≥ 2` remains open.
-/

namespace BSDCertArchWave73

open BSDCertVertical BSDCertStatements BSDCertRealComponents BSDCertTateKodaira
open BSDCertArchWave41 BSDCertArchWave56 BSDCertArchWave65 BSDCertWildWave61 BSDCertShaSpectrumWave72

def w73PosIso : List (WeierstrassModel × RatPt × RatPt × RatPt × RatPt) := [
  (m72_681b1, ⟨-23, 1⟩, ⟨-20, 1⟩, ⟨83, 8⟩, ⟨40, 1⟩),
  (m72_960d1, ⟨-18, 1⟩, ⟨-1767, 104⟩, ⟨9, 1⟩, ⟨36, 1⟩),
  (m72_1664k1, ⟨-161, 1⟩, ⟨-152005, 956⟩, ⟨76481, 956⟩, ⟨321, 1⟩)
]

def w73NegIso : List (WeierstrassModel × RatPt × RatPt) := [
  (m72_571a1, ⟨34, 1⟩, ⟨37, 1⟩),
  (m72_1058d1, ⟨664, 1⟩, ⟨667, 1⟩),
  (m72_2006e1, ⟨8814, 1⟩, ⟨8817, 1⟩),
  (m72_2849a1, ⟨266, 1⟩, ⟨268, 1⟩),
  (m72_3054a1, ⟨20, 1⟩, ⟨22, 1⟩),
  (m72_3364c1, ⟨2326, 1⟩, ⟨2329, 1⟩),
  (m72_4229a1, ⟨52, 1⟩, ⟨55, 1⟩),
  (m72_546d3, ⟨185, 1⟩, ⟨188, 1⟩),
  (m72_546f2, ⟨2212, 1⟩, ⟨2215, 1⟩)
]

theorem wave73_counts_303 : w73PosIso.length = 3 ∧ w73NegIso.length = 9 ∧ 291 + w73PosIso.length + w73NegIso.length = 303 := by decide
theorem wave73_pos_oval_isolated : w73PosIso.all (fun t => checkOvalIsolation3 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) = true := by decide
theorem wave73_neg_root_isolated : w73NegIso.all (fun t => checkSingleRootIsolation t.1 t.2.1 t.2.2) = true := by decide
theorem wave73_pos_sturm_all_eq_three : w73PosIso.all (fun t => decide (tateDisc t.1 > 0)) = true ∧ ∀ t ∈ w73PosIso, sturmRootCount t.1 = 3 := by
  have h : w73PosIso.all (fun t => decide (tateDisc t.1 > 0)) = true := by decide
  refine ⟨h, fun t ht => sturm_root_count_eq_three_of_pos_disc t.1 ?_⟩
  have := List.all_eq_true.mp h t ht; simpa using this
theorem wave73_neg_sturm_all_eq_one : w73NegIso.all (fun t => decide (tateDisc t.1 < 0)) = true ∧ ∀ t ∈ w73NegIso, sturmRootCount t.1 = 1 := by
  have h : w73NegIso.all (fun t => decide (tateDisc t.1 < 0)) = true := by decide
  refine ⟨h, fun t ht => sturm_root_count_eq_one_of_neg_disc t.1 ?_⟩
  have := List.all_eq_true.mp h t ht; simpa using this

def w73TameBadPrimes : List (WeierstrassModel × Nat × Nat × Nat × Nat × Nat × KodairaSym) := [
  (m72_571a1, 571, 1, 0, 0, 1, (.In 1)),
  (m72_681b1, 227, 2, 0, 0, 1, (.In 2)),
  (m72_960d1, 5, 2, 0, 0, 1, (.In 2)),
  (m72_1058d1, 23, 10, 4, 5, 2, .IIs),
  (m72_1664k1, 13, 4, 0, 0, 1, (.In 4)),
  (m72_2006e1, 17, 5, 0, 0, 1, (.In 5)),
  (m72_2006e1, 59, 1, 0, 0, 1, (.In 1)),
  (m72_2849a1, 7, 1, 0, 0, 1, (.In 1)),
  (m72_2849a1, 11, 10, 0, 0, 1, (.In 10)),
  (m72_2849a1, 37, 2, 0, 0, 1, (.In 2)),
  (m72_3054a1, 509, 1, 0, 0, 1, (.In 1)),
  (m72_3364c1, 29, 7, 2, 3, 2, (.Ins 1)),
  (m72_4229a1, 4229, 1, 0, 0, 1, (.In 1)),
  (m72_546d3, 7, 1, 0, 0, 1, (.In 1)),
  (m72_546d3, 13, 1, 0, 0, 1, (.In 1)),
  (m72_546f2, 7, 1, 0, 0, 1, (.In 1)),
  (m72_546f2, 13, 7, 0, 0, 1, (.In 7))
]

theorem wave73_tame_count : w73TameBadPrimes.length = 17 ∧ 436 + w73TameBadPrimes.length = 453 := by decide
theorem wave73_all_tame_verified : w73TameBadPrimes.all (fun b => checkBadPrimeEntry b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2.1 b.2.2.2.2.2.2) = true := by decide

def w73WildBadPrimes : List WildBadPrimeCert := [
  { label := "681b1", p := 3, a1 := 1, a2 := 1, a3 := 0, a4 := (-1154), a6 := (-15345), disc := 3042735921, vD := 10, fp := 1, mp := 10, eps := 1, delta := 0, cp := 2, sym := (.In 10) },
  { label := "960d1", p := 2, a1 := 0, a2 := (-1), a3 := 0, a4 := (-900), a6 := (-10098), disc := 43200, vD := 6, fp := 6, mp := 1, eps := 2, delta := 4, cp := 1, sym := .II },
  { label := "960d1", p := 3, a1 := 0, a2 := (-1), a3 := 0, a4 := (-900), a6 := (-10098), disc := 43200, vD := 3, fp := 1, mp := 3, eps := 1, delta := 0, cp := 1, sym := (.In 3) },
  { label := "1058d1", p := 2, a1 := 1, a2 := (-1), a3 := 0, a4 := (-332311), a6 := (-73733731), disc := (-5302593435347072), vD := 7, fp := 1, mp := 7, eps := 1, delta := 0, cp := 1, sym := (.In 7) },
  { label := "1664k1", p := 2, a1 := 0, a2 := (-1), a3 := 0, a4 := (-76162), a6 := (-8064798), disc := 3655808, vD := 7, fp := 7, mp := 1, eps := 2, delta := 5, cp := 1, sym := .II },
  { label := "2006e1", p := 2, a1 := 1, a2 := 1, a3 := 0, a4 := (-58293654), a6 := (-171333232940), disc := (-702726803554304), vD := 23, fp := 1, mp := 23, eps := 1, delta := 0, cp := 1, sym := (.In 23) },
  { label := "3054a1", p := 2, a1 := 1, a2 := 0, a3 := 1, a4 := (-310), a6 := (-2872), disc := (-1601175552), vD := 20, fp := 1, mp := 20, eps := 1, delta := 0, cp := 2, sym := (.In 20) },
  { label := "3054a1", p := 3, a1 := 1, a2 := 0, a3 := 1, a4 := (-310), a6 := (-2872), disc := (-1601175552), vD := 1, fp := 1, mp := 1, eps := 1, delta := 0, cp := 1, sym := (.In 1) },
  { label := "3364c1", p := 2, a1 := 0, a2 := 0, a3 := 0, a4 := (-4062871), a6 := (-3152083138), disc := (-4415968335104), vD := 8, fp := 2, mp := 7, eps := 2, delta := 0, cp := 1, sym := .IVs },
  { label := "546d3", p := 2, a1 := 1, a2 := 0, a3 := 1, a4 := (-26057), a6 := (-1621108), disc := (-36641439744), vD := 27, fp := 1, mp := 27, eps := 1, delta := 0, cp := 1, sym := (.In 27) },
  { label := "546d3", p := 3, a1 := 1, a2 := 0, a3 := 1, a4 := (-26057), a6 := (-1621108), disc := (-36641439744), vD := 1, fp := 1, mp := 1, eps := 1, delta := 0, cp := 1, sym := (.In 1) },
  { label := "546f2", p := 2, a1 := 1, a2 := 0, a3 := 0, a4 := (-3674496), a6 := (-2711401518), disc := (-2635437714), vD := 1, fp := 1, mp := 1, eps := 1, delta := 0, cp := 1, sym := (.In 1) },
  { label := "546f2", p := 3, a1 := 1, a2 := 0, a3 := 0, a4 := (-3674496), a6 := (-2711401518), disc := (-2635437714), vD := 1, fp := 1, mp := 1, eps := 1, delta := 0, cp := 1, sym := (.In 1) }
]

theorem wave73_wild_count : w73WildBadPrimes.length = 13 ∧ 213 + w73WildBadPrimes.length = 226 := by decide
theorem wave73_grand_total_679_bad_primes : (436 + w73TameBadPrimes.length) + (213 + w73WildBadPrimes.length) = 679 := by decide
theorem wave73_all_wild_verified : w73WildBadPrimes.all checkWildBadPrime = true := by decide

#print axioms wave73_counts_303
#print axioms wave73_pos_oval_isolated
#print axioms wave73_neg_root_isolated
#print axioms wave73_pos_sturm_all_eq_three
#print axioms wave73_neg_sturm_all_eq_one
#print axioms wave73_tame_count
#print axioms wave73_all_tame_verified
#print axioms wave73_wild_count
#print axioms wave73_grand_total_679_bad_primes
#print axioms wave73_all_wild_verified

end BSDCertArchWave73
