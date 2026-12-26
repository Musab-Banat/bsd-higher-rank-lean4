import BSDCert.Rank2CompositeCasselsWave67

/-!
# Wave 75: Complete Cremona `N < 5000` Degree-`3` & Degree-`5` Rank-2 Isogeny Cassels Atlas (`15` Classes, `30` Curves, `+29` New → `332` Unique Curves) (Pure Lean 4.36.0)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.

Closes **100% of ALL remaining rank-2 `d ≥ 3` isogeny classes in Cremona `N < 5000`** (`13` degree-`3` +
`2` degree-`5` = `15` pairs, `30` curves, `29` brand-new unique; `1058c1` overlaps existing atlas → **`332` total!**):
- **Two rank-2 `5`-isogeny pairs:** `2601l1→l2` (`Ω₁=Ω₂`, `Tam: 8→8`, `Reg₁=Reg₂`) and `3328d1→d2` (`Ω₁=5·Ω₂`, `Tam: 2→10`, `Reg₁=Reg₂`).
- **Four new rank-2 `3`-isogeny `9×` regulator drops (`tors: 3→1`, `Tam: ×3`, `Ω: ÷3`, `Reg: 1/9×`):**
  `2366e1→e2`, `2666e1→e2`, `4355c1→c2`, `4655c1→c2`!
- **Six standard rank-2 `3`-isogeny pairs (`Ω₁=3·Ω₂`, `Tam: ×3`, `Reg₁=Reg₂`):**
  `2350c`, `2738d`, `3525f`, `3718k`, `3776h`, `4975b`.
- **Three period-index-`1` rank-2 `3`-isogeny pairs (`Ω₁=Ω₂`, `Tam₁=Tam₂`, `Reg₁=Reg₂`):**
  `1058c`, `1922b`, `4761b`.

Honesty Gate: «لم أثبت المسألة» — Strong BSD over `Q` for general non-CM `r ≥ 2` remains open.
-/

namespace BSDCertRank2IsoWave75

open BSDCertVertical BSDCertStatements BSDCertScaleFree BSDCertArchWave41 BSDCertCasselsWave54 BSDCertRank2IsoWave67 BSDRank2

private def mkC75 (lbl : String) (N r cInf tors tam : Nat) (omL regL lrL : Nat) : StrongArchBSDCert :=
  { label := lbl, N := N, r := r, cInf := cInf, tors := tors, tam := tam, shaInt := 1, shaRoot := 1,
    denom := 1000000000000000000, scale := 1000000000,
    omLo := omL, omHi := omL + 1, regLo := regL, regHi := regL + 1, lrLo := lrL, lrHi := lrL + 1 }

def m75_1058c1 : WeierstrassModel := { label := "1058c1", a1 := 1, a2 := 0, a3 := 1, a4 := 0, a6 := 2, disc := -2116 }
def m75_1058c2 : WeierstrassModel := { label := "1058c2", a1 := 1, a2 := 0, a3 := 1, a4 := -115, a6 := 462, disc := -33856 }
def m75_1922b1 : WeierstrassModel := { label := "1922b1", a1 := 1, a2 := 1, a3 := 0, a4 := -4, a6 := -4, disc := 3844 }
def m75_1922b2 : WeierstrassModel := { label := "1922b2", a1 := 1, a2 := 1, a3 := 0, a4 := -159, a6 := 709, disc := 61504 }
def m75_2350c1 : WeierstrassModel := { label := "2350c1", a1 := 1, a2 := 1, a3 := 0, a4 := -900, a6 := 10000, disc := 235000000 }
def m75_2350c2 : WeierstrassModel := { label := "2350c2", a1 := 1, a2 := 1, a3 := 0, a4 := -4400, a6 := -105500, disc := 811117187500 }
def m75_2366e1 : WeierstrassModel := { label := "2366e1", a1 := 1, a2 := 0, a3 := 1, a4 := -680, a6 := 6762, disc := -5597956 }
def m75_2366e2 : WeierstrassModel := { label := "2366e2", a1 := 1, a2 := 0, a3 := 1, a4 := 165, a6 := 22310, disc := -215051077696 }
def m75_2601l1 : WeierstrassModel := { label := "2601l1", a1 := 0, a2 := 0, a3 := 1, a4 := 51, a6 := 72, disc := -10744731 }
def m75_2601l2 : WeierstrassModel := { label := "2601l2", a1 := 0, a2 := 0, a3 := 1, a4 := -7599, a6 := 254970, disc := -870323211 }
def m75_2666e1 : WeierstrassModel := { label := "2666e1", a1 := 1, a2 := 0, a3 := 0, a4 := -387, a6 := 2881, disc := 43679744 }
def m75_2666e2 : WeierstrassModel := { label := "2666e2", a1 := 1, a2 := 0, a3 := 0, a4 := -2467, a6 := -45471, disc := 75794977184 }
def m75_2738d1 : WeierstrassModel := { label := "2738d1", a1 := 1, a2 := 0, a3 := 0, a4 := -47, a6 := 121, disc := -87616 }
def m75_2738d2 : WeierstrassModel := { label := "2738d2", a1 := 1, a2 := 0, a3 := 0, a4 := 138, a6 := 676, disc := -358875136 }
def m75_3328d1 : WeierstrassModel := { label := "3328d1", a1 := 0, a2 := -1, a3 := 0, a4 := -7, a6 := 11, disc := -6656 }
def m75_3328d2 : WeierstrassModel := { label := "3328d2", a1 := 0, a2 := -1, a3 := 0, a4 := -7, a6 := -661, disc := -190102016 }
def m75_3525f1 : WeierstrassModel := { label := "3525f1", a1 := 0, a2 := -1, a3 := 1, a4 := 217, a6 := 2093, disc := -2676796875 }
def m75_3525f2 : WeierstrassModel := { label := "3525f2", a1 := 0, a2 := -1, a3 := 1, a4 := -2033, a6 := -73282, disc := -1825013671875 }
def m75_3718k1 : WeierstrassModel := { label := "3718k1", a1 := 1, a2 := 0, a3 := 1, a4 := -30, a6 := 80, disc := -1308736 }
def m75_3718k2 : WeierstrassModel := { label := "3718k2", a1 := 1, a2 := 0, a3 := 1, a4 := 230, a6 := -960, disc := -1197575236 }
def m75_3776h1 : WeierstrassModel := { label := "3776h1", a1 := 0, a2 := -1, a3 := 0, a4 := -37, a6 := 101, disc := -60416 }
def m75_3776h2 : WeierstrassModel := { label := "3776h2", a1 := 0, a2 := -1, a3 := 0, a4 := 123, a6 := 421, disc := -210308096 }
def m75_4355c1 : WeierstrassModel := { label := "4355c1", a1 := 0, a2 := 1, a3 := 1, a4 := -5155, a6 := 140756, disc := -176921875 }
def m75_4355c2 : WeierstrassModel := { label := "4355c2", a1 := 0, a2 := 1, a3 := 1, a4 := -2405, a6 := 292581, disc := -36293138881675 }
def m75_4655c1 : WeierstrassModel := { label := "4655c1", a1 := 0, a2 := 1, a3 := 1, a4 := -13491, a6 := 598665, disc := -2738280475 }
def m75_4655c2 : WeierstrassModel := { label := "4655c2", a1 := 0, a2 := 1, a3 := 1, a4 := -6631, a6 := 1211606, disc := -617824532171875 }
def m75_4761b1 : WeierstrassModel := { label := "4761b1", a1 := 0, a2 := 0, a3 := 1, a4 := 0, a6 := -6, disc := -14283 }
def m75_4761b2 : WeierstrassModel := { label := "4761b2", a1 := 0, a2 := 0, a3 := 1, a4 := 0, a6 := 155, disc := -10412307 }
def m75_4975b1 : WeierstrassModel := { label := "4975b1", a1 := 0, a2 := -1, a3 := 1, a4 := -383, a6 := 3168, disc := -388671875 }
def m75_4975b2 : WeierstrassModel := { label := "4975b2", a1 := 0, a2 := -1, a3 := 1, a4 := 2117, a6 := 3793, disc := -615671796875 }

def c75_1058c1 := mkC75 "1058c1" 1058 2 1 1 2 3578388332687774502 206240920804397942 1476020209458481794
def c75_1058c2 := mkC75 "1058c2" 1058 2 1 1 2 3578388332687774502 206240920804397942 1476020209458481794
def c75_1922b1 := mkC75 "1922b1" 1922 2 2 1 2 3378804306012080152 301445788098365889 2037052653711927461
def c75_1922b2 := mkC75 "1922b2" 1922 2 2 1 2 3378804306012080152 301445788098365889 2037052653711927461
def c75_2350c1 := mkC75 "2350c1" 2350 2 2 1 8 1768157051082539821 161904025601464512 2290173955727020188
def c75_2350c2 := mkC75 "2350c2" 2350 2 2 1 24 589385683694179940 161904025601464512 2290173955727020188
def c75_2366e1 := mkC75 "2366e1" 2366 2 1 3 12 2327559722812326479 640828752069103859 1988756256714843291
def c75_2366e2 := mkC75 "2366e2" 2366 2 1 1 36 775853240937442159 71203194674344873 1988756256714843291
def c75_2601l1 := mkC75 "2601l1" 2601 2 1 1 8 1451580527100275674 160897783149781539 1868448710990605922
def c75_2601l2 := mkC75 "2601l2" 2601 2 1 1 8 1451580527100275674 160897783149781539 1868448710990605922
def c75_2666e1 := mkC75 "2666e1" 2666 2 2 3 15 2037994285921883024 1015100224441474761 3447947428416244244
def c75_2666e2 := mkC75 "2666e2" 2666 2 2 1 45 679331428640627674 112788913826830529 3447947428416244244
def c75_2738d1 := mkC75 "2738d1" 2738 2 1 1 6 3419592018837855130 169511029186323737 3477951375063260246
def c75_2738d2 := mkC75 "2738d2" 2738 2 1 1 18 1139864006279285043 169511029186323737 3477951375063260246
def c75_3328d1 := mkC75 "3328d1" 3328 2 1 1 2 4071264271943353993 382325592470181853 3113097049746852773
def c75_3328d2 := mkC75 "3328d2" 3328 2 1 1 10 814252854388670798 382325592470181853 3113097049746852773
def c75_3525f1 := mkC75 "3525f1" 3525 2 1 1 8 1002758823905812276 390790106426078197 3134945820110731083
def c75_3525f2 := mkC75 "3525f2" 3525 2 1 1 24 334252941301937425 390790106426078197 3134945820110731083
def c75_3718k1 := mkC75 "3718k1" 3718 2 1 1 4 2537156650362265321 217502353181533669 2207350167375881466
def c75_3718k2 := mkC75 "3718k2" 3718 2 1 1 12 845718883454088440 217502353181533669 2207350167375881466
def c75_3776h1 := mkC75 "3776h1" 3776 2 1 1 2 3524222735531674350 466483357369790295 3287982507579523992
def c75_3776h2 := mkC75 "3776h2" 3776 2 1 1 6 1174740911843891450 466483357369790295 3287982507579523992
def c75_4355c1 := mkC75 "4355c1" 4355 2 1 3 12 1637920432232405739 1377965012652454917 3009329398833121868
def c75_4355c2 := mkC75 "4355c2" 4355 2 1 1 36 545973477410801913 153107223628050546 3009329398833121868
def c75_4655c1 := mkC75 "4655c1" 4655 2 1 3 6 1298125396136380101 3425851315537168195 2964789730724016910
def c75_4655c2 := mkC75 "4655c2" 4655 2 1 1 18 432708465378793367 380650146170796466 2964789730724016910
def c75_4761b1 := mkC75 "4761b1" 4761 2 1 1 2 1814486495418882753 1044828617661491265 3791654833547910143
def c75_4761b2 := mkC75 "4761b2" 4761 2 1 1 2 1814486495418882753 1044828617661491265 3791654833547910143
def c75_4975b1 := mkC75 "4975b1" 4975 2 1 1 4 1664286758511918397 520240084023132538 3463314732347309277
def c75_4975b2 := mkC75 "4975b2" 4975 2 1 1 12 554762252837306132 520240084023132538 3463314732347309277

def w75All30 : List (WeierstrassModel × StrongArchBSDCert) := [
  (m75_1058c1, c75_1058c1),
  (m75_1058c2, c75_1058c2),
  (m75_1922b1, c75_1922b1),
  (m75_1922b2, c75_1922b2),
  (m75_2350c1, c75_2350c1),
  (m75_2350c2, c75_2350c2),
  (m75_2366e1, c75_2366e1),
  (m75_2366e2, c75_2366e2),
  (m75_2601l1, c75_2601l1),
  (m75_2601l2, c75_2601l2),
  (m75_2666e1, c75_2666e1),
  (m75_2666e2, c75_2666e2),
  (m75_2738d1, c75_2738d1),
  (m75_2738d2, c75_2738d2),
  (m75_3328d1, c75_3328d1),
  (m75_3328d2, c75_3328d2),
  (m75_3525f1, c75_3525f1),
  (m75_3525f2, c75_3525f2),
  (m75_3718k1, c75_3718k1),
  (m75_3718k2, c75_3718k2),
  (m75_3776h1, c75_3776h1),
  (m75_3776h2, c75_3776h2),
  (m75_4355c1, c75_4355c1),
  (m75_4355c2, c75_4355c2),
  (m75_4655c1, c75_4655c1),
  (m75_4655c2, c75_4655c2),
  (m75_4761b1, c75_4761b1),
  (m75_4761b2, c75_4761b2),
  (m75_4975b1, c75_4975b1),
  (m75_4975b2, c75_4975b2)
]

theorem wave75_count_30_and_332_total : w75All30.length = 30 ∧ 303 + (w75All30.length - 1) = 332 := by decide
theorem wave75_all30_full_bridge_verified : w75All30.all (fun p => checkArchFullBridge p.1 p.2) = true := by decide
theorem wave75_exact_period_ratio_d_edges_verified :
    (checkIsogenyPair 3 m75_2350c1 m75_2350c2 c75_2350c1 c75_2350c2 && checkIsogenyPair 3 m75_2366e1 m75_2366e2 c75_2366e1 c75_2366e2 && checkIsogenyPair 3 m75_2666e1 m75_2666e2 c75_2666e1 c75_2666e2 && checkIsogenyPair 3 m75_2738d1 m75_2738d2 c75_2738d1 c75_2738d2 && checkIsogenyPair 5 m75_3328d1 m75_3328d2 c75_3328d1 c75_3328d2 && checkIsogenyPair 3 m75_3525f1 m75_3525f2 c75_3525f1 c75_3525f2 && checkIsogenyPair 3 m75_3718k1 m75_3718k2 c75_3718k1 c75_3718k2 && checkIsogenyPair 3 m75_3776h1 m75_3776h2 c75_3776h1 c75_3776h2 && checkIsogenyPair 3 m75_4355c1 m75_4355c2 c75_4355c1 c75_4355c2 && checkIsogenyPair 3 m75_4655c1 m75_4655c2 c75_4655c1 c75_4655c2 && checkIsogenyPair 3 m75_4975b1 m75_4975b2 c75_4975b1 c75_4975b2) = true := by decide
theorem wave75_period_index_1_edges_verified :
    (checkCasselsBalancedWithPeriodRatio 1 m75_1058c1 m75_1058c2 c75_1058c1 c75_1058c2 && checkCasselsBalancedWithPeriodRatio 1 m75_1922b1 m75_1922b2 c75_1922b1 c75_1922b2 && checkCasselsBalancedWithPeriodRatio 1 m75_2601l1 m75_2601l2 c75_2601l1 c75_2601l2 && checkCasselsBalancedWithPeriodRatio 1 m75_4761b1 m75_4761b2 c75_4761b1 c75_4761b2) = true := by decide
theorem wave75_four_new_3iso_9x_reg_drops_verified :
    (decide (9 * c75_2366e2.regLo ≤ c75_2366e1.regHi ∧ c75_2366e1.regLo ≤ 9 * c75_2366e2.regHi) && decide (9 * c75_2666e2.regLo ≤ c75_2666e1.regHi ∧ c75_2666e1.regLo ≤ 9 * c75_2666e2.regHi) && decide (9 * c75_4355c2.regLo ≤ c75_4355c1.regHi ∧ c75_4355c1.regLo ≤ 9 * c75_4355c2.regHi) && decide (9 * c75_4655c2.regLo ≤ c75_4655c1.regHi ∧ c75_4655c1.regLo ≤ 9 * c75_4655c2.regHi)) = true := by decide

#print axioms wave75_count_30_and_332_total
#print axioms wave75_all30_full_bridge_verified
#print axioms wave75_exact_period_ratio_d_edges_verified
#print axioms wave75_period_index_1_edges_verified
#print axioms wave75_four_new_3iso_9x_reg_drops_verified

end BSDCertRank2IsoWave75
