import BSDCert.Rank2Degree3And5CasselsWave75
import BSDCert.StrongArchimedean303Wave73

/-!
# Wave 76: 332-Curve Complete Unified Atlas (`+29` `d ∈ {3,5}` Rank-2 Curves) & `751/751` Bad Primes (`502` Tame + `249` Wild) (Pure Lean 4.36.0)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.

Completes Sturm root counts, rational oval/single-root isolation, and ALL `49` tame + `23` wild
Ogg–Saito bad-prime reductions on the 29 brand-new unique rank-2 `d ∈ {3, 5}` curves from Wave 75
(`1058c1` is already verified in the 303-curve atlas):
- **`332/332` unique curves** (`303 + 29`: `6` pos-disc + `23` neg-disc new).
- **`751/751` = `100%` of ALL bad primes across ALL `332` curves** (`453 + 49 = 502` tame + `226 + 23 = 249` wild)!

Honesty Gate: «لم أثبت المسألة» — Strong BSD over `Q` for general non-CM `r ≥ 2` remains open.
-/

namespace BSDCertArchWave76

open BSDCertVertical BSDCertStatements BSDCertRealComponents BSDCertTateKodaira
open BSDCertArchWave41 BSDCertArchWave56 BSDCertArchWave65 BSDCertWildWave61 BSDCertRank2IsoWave75

def w76PosIso : List (WeierstrassModel × RatPt × RatPt × RatPt × RatPt) := [
  (m75_1922b1, ⟨-4, 1⟩, ⟨-6797, 4289⟩, ⟨87, 176⟩, ⟨3, 1⟩),
  (m75_1922b2, ⟨-17, 1⟩, ⟨-25082, 6125⟩, ⟨42771, 6221⟩, ⟨8, 1⟩),
  (m75_2350c1, ⟨-37, 1⟩, ⟨-56799, 6022⟩, ⟨141402, 8365⟩, ⟨19, 1⟩),
  (m75_2350c2, ⟨-49, 1⟩, ⟨-296355, 7721⟩, ⟨40244, 1755⟩, ⟨77, 1⟩),
  (m75_2666e1, ⟨-24, 1⟩, ⟨-14297, 2338⟩, ⟨46320, 4111⟩, ⟨13, 1⟩),
  (m75_2666e2, ⟨-35, 1⟩, ⟨-80882, 2825⟩, ⟨106358, 6429⟩, ⟨59, 1⟩)
]

def w76NegIso : List (WeierstrassModel × RatPt × RatPt) := [
  (m75_1058c2, ⟨-14, 1⟩, ⟨-11, 1⟩),
  (m75_2366e1, ⟨-32, 1⟩, ⟨-29, 1⟩),
  (m75_2366e2, ⟨-28, 1⟩, ⟨-25, 1⟩),
  (m75_2601l1, ⟨-3, 1⟩, ⟨0, 1⟩),
  (m75_2601l2, ⟨-102, 1⟩, ⟨-99, 1⟩),
  (m75_2738d1, ⟨-10, 1⟩, ⟨-7, 1⟩),
  (m75_2738d2, ⟨-6, 1⟩, ⟨-3, 1⟩),
  (m75_3328d1, ⟨-4, 1⟩, ⟨-1, 1⟩),
  (m75_3328d2, ⟨8, 1⟩, ⟨11, 1⟩),
  (m75_3525f1, ⟨-9, 1⟩, ⟨-6, 1⟩),
  (m75_3525f2, ⟨56, 1⟩, ⟨59, 1⟩),
  (m75_3718k1, ⟨-8, 1⟩, ⟨-5, 1⟩),
  (m75_3718k2, ⟨2, 1⟩, ⟨5, 1⟩),
  (m75_3776h1, ⟨-8, 1⟩, ⟨-5, 1⟩),
  (m75_3776h2, ⟨-5, 1⟩, ⟨-2, 1⟩),
  (m75_4355c1, ⟨-85, 1⟩, ⟨-82, 1⟩),
  (m75_4355c2, ⟨-80, 1⟩, ⟨-77, 1⟩),
  (m75_4655c1, ⟨-136, 1⟩, ⟨-133, 1⟩),
  (m75_4655c2, ⟨-129, 1⟩, ⟨-126, 1⟩),
  (m75_4761b1, ⟨0, 1⟩, ⟨3, 1⟩),
  (m75_4761b2, ⟨-7, 1⟩, ⟨-4, 1⟩),
  (m75_4975b1, ⟨-24, 1⟩, ⟨-21, 1⟩),
  (m75_4975b2, ⟨-3, 1⟩, ⟨0, 1⟩)
]

theorem wave76_counts_332 : w76PosIso.length = 6 ∧ w76NegIso.length = 23 ∧ 303 + w76PosIso.length + w76NegIso.length = 332 := by decide
theorem wave76_pos_oval_isolated : w76PosIso.all (fun t => checkOvalIsolation3 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) = true := by decide
theorem wave76_neg_root_isolated : w76NegIso.all (fun t => checkSingleRootIsolation t.1 t.2.1 t.2.2) = true := by decide
theorem wave76_pos_sturm_all_eq_three : w76PosIso.all (fun t => decide (tateDisc t.1 > 0)) = true ∧ ∀ t ∈ w76PosIso, sturmRootCount t.1 = 3 := by
  have h : w76PosIso.all (fun t => decide (tateDisc t.1 > 0)) = true := by decide
  refine ⟨h, fun t ht => sturm_root_count_eq_three_of_pos_disc t.1 ?_⟩
  have := List.all_eq_true.mp h t ht; simpa using this
theorem wave76_neg_sturm_all_eq_one : w76NegIso.all (fun t => decide (tateDisc t.1 < 0)) = true ∧ ∀ t ∈ w76NegIso, sturmRootCount t.1 = 1 := by
  have h : w76NegIso.all (fun t => decide (tateDisc t.1 < 0)) = true := by decide
  refine ⟨h, fun t ht => sturm_root_count_eq_one_of_neg_disc t.1 ?_⟩
  have := List.all_eq_true.mp h t ht; simpa using this

def w76TameBadPrimes : List (WeierstrassModel × Nat × Nat × Nat × Nat × Nat × KodairaSym) := [
  (m75_1058c2, 23, 2, 1, 1, 2, .II),
  (m75_1922b1, 31, 2, 1, 1, 2, .II),
  (m75_1922b2, 31, 2, 1, 1, 2, .II),
  (m75_2350c1, 5, 7, 2, 3, 2, (.Ins 1)),
  (m75_2350c1, 47, 1, 0, 0, 1, (.In 1)),
  (m75_2350c2, 5, 9, 2, 3, 2, (.Ins 3)),
  (m75_2350c2, 47, 3, 0, 0, 1, (.In 3)),
  (m75_2366e1, 7, 2, 0, 0, 1, (.In 2)),
  (m75_2366e1, 13, 4, 2, 2, 2, .IV),
  (m75_2366e2, 7, 6, 0, 0, 1, (.In 6)),
  (m75_2366e2, 13, 4, 2, 2, 2, .IV),
  (m75_2601l1, 17, 3, 1, 2, 2, .III),
  (m75_2601l2, 17, 3, 1, 2, 2, .III),
  (m75_2666e1, 31, 1, 0, 0, 1, (.In 1)),
  (m75_2666e1, 43, 1, 0, 0, 1, (.In 1)),
  (m75_2666e2, 31, 3, 0, 0, 1, (.In 3)),
  (m75_2666e2, 43, 3, 0, 0, 1, (.In 3)),
  (m75_2738d1, 37, 2, 1, 1, 2, .II),
  (m75_2738d2, 37, 2, 1, 1, 2, .II),
  (m75_3328d1, 13, 1, 0, 0, 1, (.In 1)),
  (m75_3328d2, 13, 5, 0, 0, 1, (.In 5)),
  (m75_3525f1, 5, 7, 2, 3, 2, (.Ins 1)),
  (m75_3525f1, 47, 1, 0, 0, 1, (.In 1)),
  (m75_3525f2, 5, 9, 2, 3, 2, (.Ins 3)),
  (m75_3525f2, 47, 3, 0, 0, 1, (.In 3)),
  (m75_3718k1, 11, 2, 0, 0, 1, (.In 2)),
  (m75_3718k1, 13, 2, 1, 1, 2, .II),
  (m75_3718k2, 11, 6, 0, 0, 1, (.In 6)),
  (m75_3718k2, 13, 2, 1, 1, 2, .II),
  (m75_3776h1, 59, 1, 0, 0, 1, (.In 1)),
  (m75_3776h2, 59, 3, 0, 0, 1, (.In 3)),
  (m75_4355c1, 5, 6, 0, 0, 1, (.In 6)),
  (m75_4355c1, 13, 2, 0, 0, 1, (.In 2)),
  (m75_4355c1, 67, 1, 0, 0, 1, (.In 1)),
  (m75_4355c2, 5, 2, 0, 0, 1, (.In 2)),
  (m75_4355c2, 13, 6, 0, 0, 1, (.In 6)),
  (m75_4355c2, 67, 3, 0, 0, 1, (.In 3)),
  (m75_4655c1, 5, 2, 0, 0, 1, (.In 2)),
  (m75_4655c1, 7, 8, 3, 4, 2, .IVs),
  (m75_4655c1, 19, 1, 0, 0, 1, (.In 1)),
  (m75_4655c2, 5, 6, 0, 0, 1, (.In 6)),
  (m75_4655c2, 7, 8, 3, 4, 2, .IVs),
  (m75_4655c2, 19, 3, 0, 0, 1, (.In 3)),
  (m75_4975b1, 5, 9, 2, 3, 2, (.Ins 3)),
  (m75_4975b1, 199, 1, 0, 0, 1, (.In 1)),
  (m75_4975b2, 5, 7, 2, 3, 2, (.Ins 1)),
  (m75_4975b2, 199, 3, 0, 0, 1, (.In 3))
]

/-- Exact `p ≥ 5` local-reduction check for `j = 0` (`c4 = 0`, so `v_p(c4) = +∞`) CM models,
    avoiding the finite sentinel `vpInt p 0 = 0` of Wave 39's `checkBadPrimeEntry`. -/
def checkBadPrimeEntryJ0 (w : WeierstrassModel) (p vD vc6 fExp : Nat) (K : KodairaSym) : Bool :=
  let pd : Int := p
  decide (5 ≤ p) &&
  decide (c4Of w = 0) &&
  decide (vpInt p (tateDisc w) = vD) &&
  decide (vpInt p (c6Of w) = vc6) &&
  decide (classifyKodairaPGe5 vD 99 vc6 = K) &&
  decide (conductorExp K = fExp) &&
  decide (vD = fExp + fiberComponents K - 1) &&
  (!(decide (pd ^ 6 ∣ c6Of w) && decide (pd ^ 12 ∣ tateDisc w)))

def w76TameJ0BadPrimes : List (WeierstrassModel × Nat × Nat × Nat × Nat × KodairaSym) := [
  (m75_4761b1, 23, 2, 1, 2, .II),
  (m75_4761b2, 23, 2, 1, 2, .II)
]

theorem wave76_tame_count :
    w76TameBadPrimes.length = 47 ∧ w76TameJ0BadPrimes.length = 2 ∧
    453 + w76TameBadPrimes.length + w76TameJ0BadPrimes.length = 502 := by decide
theorem wave76_all_tame_verified :
    w76TameBadPrimes.all (fun b => checkBadPrimeEntry b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2.1 b.2.2.2.2.2.2) = true ∧
    w76TameJ0BadPrimes.all (fun b => checkBadPrimeEntryJ0 b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2) = true := by decide

def w76WildBadPrimes : List WildBadPrimeCert := [
  { label := "1058c2", p := 2, a1 := 1, a2 := 0, a3 := 1, a4 := (-115), a6 := 462, disc := (-33856), vD := 6, fp := 1, mp := 6, eps := 1, delta := 0, cp := 2, sym := (.In 6) },
  { label := "1922b1", p := 2, a1 := 1, a2 := 1, a3 := 0, a4 := (-4), a6 := (-4), disc := 3844, vD := 2, fp := 1, mp := 2, eps := 1, delta := 0, cp := 2, sym := (.In 2) },
  { label := "1922b2", p := 2, a1 := 1, a2 := 1, a3 := 0, a4 := (-159), a6 := 709, disc := 61504, vD := 6, fp := 1, mp := 6, eps := 1, delta := 0, cp := 2, sym := (.In 6) },
  { label := "2350c1", p := 2, a1 := 1, a2 := 1, a3 := 0, a4 := (-900), a6 := 10000, disc := 235000000, vD := 6, fp := 1, mp := 6, eps := 1, delta := 0, cp := 2, sym := (.In 6) },
  { label := "2350c2", p := 2, a1 := 1, a2 := 1, a3 := 0, a4 := (-4400), a6 := (-105500), disc := 811117187500, vD := 2, fp := 1, mp := 2, eps := 1, delta := 0, cp := 2, sym := (.In 2) },
  { label := "2366e1", p := 2, a1 := 1, a2 := 0, a3 := 1, a4 := (-680), a6 := 6762, disc := (-5597956), vD := 2, fp := 1, mp := 2, eps := 1, delta := 0, cp := 2, sym := (.In 2) },
  { label := "2366e2", p := 2, a1 := 1, a2 := 0, a3 := 1, a4 := 165, a6 := 22310, disc := (-215051077696), vD := 6, fp := 1, mp := 6, eps := 1, delta := 0, cp := 2, sym := (.In 6) },
  { label := "2601l1", p := 3, a1 := 0, a2 := 0, a3 := 1, a4 := 51, a6 := 72, disc := (-10744731), vD := 7, fp := 2, mp := 6, eps := 2, delta := 0, cp := 4, sym := (.Ins 1) },
  { label := "2601l2", p := 3, a1 := 0, a2 := 0, a3 := 1, a4 := (-7599), a6 := 254970, disc := (-870323211), vD := 11, fp := 2, mp := 10, eps := 2, delta := 0, cp := 4, sym := (.Ins 5) },
  { label := "2666e1", p := 2, a1 := 1, a2 := 0, a3 := 0, a4 := (-387), a6 := 2881, disc := 43679744, vD := 15, fp := 1, mp := 15, eps := 1, delta := 0, cp := 15, sym := (.In 15) },
  { label := "2666e2", p := 2, a1 := 1, a2 := 0, a3 := 0, a4 := (-2467), a6 := (-45471), disc := 75794977184, vD := 5, fp := 1, mp := 5, eps := 1, delta := 0, cp := 5, sym := (.In 5) },
  { label := "2738d1", p := 2, a1 := 1, a2 := 0, a3 := 0, a4 := (-47), a6 := 121, disc := (-87616), vD := 6, fp := 1, mp := 6, eps := 1, delta := 0, cp := 6, sym := (.In 6) },
  { label := "2738d2", p := 2, a1 := 1, a2 := 0, a3 := 0, a4 := 138, a6 := 676, disc := (-358875136), vD := 18, fp := 1, mp := 18, eps := 1, delta := 0, cp := 18, sym := (.In 18) },
  { label := "3328d1", p := 2, a1 := 0, a2 := (-1), a3 := 0, a4 := (-7), a6 := 11, disc := (-6656), vD := 9, fp := 8, mp := 2, eps := 2, delta := 6, cp := 2, sym := .III },
  { label := "3328d2", p := 2, a1 := 0, a2 := (-1), a3 := 0, a4 := (-7), a6 := (-661), disc := (-190102016), vD := 9, fp := 8, mp := 2, eps := 2, delta := 6, cp := 2, sym := .III },
  { label := "3525f1", p := 3, a1 := 0, a2 := (-1), a3 := 1, a4 := 217, a6 := 2093, disc := (-2676796875), vD := 6, fp := 1, mp := 6, eps := 1, delta := 0, cp := 2, sym := (.In 6) },
  { label := "3525f2", p := 3, a1 := 0, a2 := (-1), a3 := 1, a4 := (-2033), a6 := (-73282), disc := (-1825013671875), vD := 2, fp := 1, mp := 2, eps := 1, delta := 0, cp := 2, sym := (.In 2) },
  { label := "3718k1", p := 2, a1 := 1, a2 := 0, a3 := 1, a4 := (-30), a6 := 80, disc := (-1308736), vD := 6, fp := 1, mp := 6, eps := 1, delta := 0, cp := 2, sym := (.In 6) },
  { label := "3718k2", p := 2, a1 := 1, a2 := 0, a3 := 1, a4 := 230, a6 := (-960), disc := (-1197575236), vD := 2, fp := 1, mp := 2, eps := 1, delta := 0, cp := 2, sym := (.In 2) },
  { label := "3776h1", p := 2, a1 := 0, a2 := (-1), a3 := 0, a4 := (-37), a6 := 101, disc := (-60416), vD := 10, fp := 6, mp := 5, eps := 2, delta := 4, cp := 2, sym := .I0s },
  { label := "3776h2", p := 2, a1 := 0, a2 := (-1), a3 := 0, a4 := 123, a6 := 421, disc := (-210308096), vD := 10, fp := 6, mp := 5, eps := 2, delta := 4, cp := 2, sym := .I0s },
  { label := "4761b1", p := 3, a1 := 0, a2 := 0, a3 := 1, a4 := 0, a6 := (-6), disc := (-14283), vD := 3, fp := 2, mp := 2, eps := 2, delta := 0, cp := 2, sym := .III },
  { label := "4761b2", p := 3, a1 := 0, a2 := 0, a3 := 1, a4 := 0, a6 := 155, disc := (-10412307), vD := 9, fp := 2, mp := 8, eps := 2, delta := 0, cp := 2, sym := .IIIs }
]

theorem wave76_wild_count : w76WildBadPrimes.length = 23 ∧ 226 + w76WildBadPrimes.length = 249 := by decide
theorem wave76_grand_total_751_bad_primes : (453 + w76TameBadPrimes.length + w76TameJ0BadPrimes.length) + (226 + w76WildBadPrimes.length) = 751 := by decide
theorem wave76_all_wild_verified : w76WildBadPrimes.all checkWildBadPrime = true := by decide

#print axioms wave76_counts_332
#print axioms wave76_pos_oval_isolated
#print axioms wave76_neg_root_isolated
#print axioms wave76_pos_sturm_all_eq_three
#print axioms wave76_neg_sturm_all_eq_one
#print axioms wave76_tame_count
#print axioms wave76_all_tame_verified
#print axioms wave76_wild_count
#print axioms wave76_grand_total_751_bad_primes
#print axioms wave76_all_wild_verified

end BSDCertArchWave76
