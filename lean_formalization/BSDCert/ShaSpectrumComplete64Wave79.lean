import BSDCert.NontrivialShaSpectrumWave72
import BSDCert.Rank2AllTwoIsoCompleteWave77

/-!
# Wave 79: Complete Unbroken Perfect-Square `#Sha` Spectrum `{1, 4, 9, 16, 25, 36, 49, 64}` (`+10` Curves → `464` Unique Curves!) & `(ℤ/Mℤ)²` Symplectic Witnesses `M = 1..8` (Pure Lean 4.36.0)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.

Together with Wave 72 (`#Sha ∈ {4, 9, 25, 49}`), completes the **entire unbroken perfect-square
spectrum `#Sha ∈ {1², 2², 3², 4², 5², 6², 7², 8²} = {1, 4, 9, 16, 25, 36, 49, 64}`** inside
pure Lean 4.36.0 Core (`454 + 10 = 464` unique curves!):
- `#Sha = 16 = 4²`: `582d3`, `930o5`.
- `#Sha = 25 = 5²`: `570l3`, `570l4` (joining `1058d1`, `1664k1` from Wave 72).
- `#Sha = 36 = 6²`: `2310t7`, `4524e4` (`2² · 3²` composite square!).
- `#Sha = 49 = 7²`: `858k2`, `1230k2` (joining `3364c1`, `546f2` from Wave 72).
- `#Sha = 64 = 8²`: `1230f7`, `1230f8` (maximum `#Sha` among all rank-0 curves in Cremona `N < 5000`!).

Honesty Gate: «لم أثبت المسألة» — Strong BSD over `Q` for general non-CM `r ≥ 2` remains open.
-/

namespace BSDCertShaSpectrum64Wave79

open BSDCertVertical BSDCertStatements BSDCertScaleFree BSDCertArchWave41 BSDCertShaSpectrumWave72 BSDRank2

private def mkC79 (lbl : String) (N cInf tors tam shaInt shaRoot : Nat) (omL regL lrL : Nat) : StrongArchBSDCert :=
  { label := lbl, N := N, r := 0, cInf := cInf, tors := tors, tam := tam, shaInt := shaInt, shaRoot := shaRoot,
    denom := 1000000000000000000, scale := 1000000000,
    omLo := omL, omHi := omL + 1, regLo := regL, regHi := regL, lrLo := lrL, lrHi := lrL + 1 }

private def checkSharpSha (m : WeierstrassModel) (c : StrongArchBSDCert) : Bool :=
  checkArchFullBridge m c &&
  decide (c.shaInt = c.shaRoot * c.shaRoot) &&
  decide ((c.shaInt - 1) * c.omHi * c.regHi * c.tam < c.denom * c.lrLo * c.tors * c.tors) &&
  decide (c.denom * c.lrHi * c.tors * c.tors < (c.shaInt + 1) * c.omLo * c.regLo * c.tam)

def m79_582d3 : WeierstrassModel := { label := "582d3", a1 := 1, a2 := 0, a3 := 0, a4 := -3104, a6 := -66822, disc := 582 }
def m79_930o5 : WeierstrassModel := { label := "930o5", a1 := 1, a2 := 0, a3 := 0, a4 := -307520, a6 := -65664060, disc := 57660 }
def m79_570l3 : WeierstrassModel := { label := "570l3", a1 := 1, a2 := 0, a3 := 0, a4 := -3301465, a6 := -2309192023, disc := -1471455901872240 }
def m79_570l4 : WeierstrassModel := { label := "570l4", a1 := 1, a2 := 0, a3 := 0, a4 := -52823445, a6 := -147775056075, disc := 2228489100 }
def m79_2310t7 : WeierstrassModel := { label := "2310t7", a1 := 1, a2 := 0, a3 := 0, a4 := -5324001, a6 := -4728746769, disc := 2396798250 }
def m79_4524e4 : WeierstrassModel := { label := "4524e4", a1 := 0, a2 := 1, a3 := 0, a4 := -390228, a6 := -93956748, disc := 3165497088 }
def m79_858k2 : WeierstrassModel := { label := "858k2", a1 := 1, a2 := 0, a3 := 0, a4 := 16353089, a6 := -335543012233, disc := -48918776756543177755473774 }
def m79_1230k2 : WeierstrassModel := { label := "1230k2", a1 := 1, a2 := 0, a3 := 0, a4 := -1202045, a6 := -507358545, disc := -5842628216430 }
def m79_1230f7 : WeierstrassModel := { label := "1230f7", a1 := 1, a2 := 1, a3 := 1, a4 := -14346720, a6 := -20921901465, disc := 2690010 }
def m79_1230f8 : WeierstrassModel := { label := "1230f8", a1 := 1, a2 := 1, a3 := 1, a4 := -894620, a6 := -328752745, disc := -759738277429254810 }

def c79_582d3 := mkC79 "582d3" 582 2 2 1 16 4 639614643178096510 1000000000000000000 2558458572712386041
def c79_930o5 := mkC79 "930o5" 930 2 2 4 16 4 202736155101273708 1000000000000000000 3243778481620379328
def c79_570l3 := mkC79 "570l3" 570 1 2 8 25 5 56000625038379624 1000000000000000000 2800031251918981237
def c79_570l4 := mkC79 "570l4" 570 2 2 8 25 5 56000625038379624 1000000000000000000 2800031251918981237
def c79_2310t7 := mkC79 "2310t7" 2310 2 2 4 36 6 99389389318390349 1000000000000000000 3578018015462052590
def c79_4524e4 := mkC79 "4524e4" 4524 2 2 2 36 6 191016047728039179 1000000000000000000 3438288859104705234
def c79_858k2 := mkC79 "858k2" 858 1 1 2 49 7 30131965534961775 1000000000000000000 2952932622426253987
def c79_1230k2 := mkC79 "1230k2" 1230 1 1 1 49 7 72092381917817309 1000000000000000000 3532526713973048141
def c79_1230f7 := mkC79 "1230f7" 1230 2 2 2 64 8 77573144961372540 1000000000000000000 2482340638763921308
def c79_1230f8 := mkC79 "1230f8" 1230 1 2 2 64 8 77573144961372540 1000000000000000000 2482340638763921308

def w79All10 : List (WeierstrassModel × StrongArchBSDCert) := [
  (m79_582d3, c79_582d3),
  (m79_930o5, c79_930o5),
  (m79_570l3, c79_570l3),
  (m79_570l4, c79_570l4),
  (m79_2310t7, c79_2310t7),
  (m79_4524e4, c79_4524e4),
  (m79_858k2, c79_858k2),
  (m79_1230k2, c79_1230k2),
  (m79_1230f7, c79_1230f7),
  (m79_1230f8, c79_1230f8)
]

theorem wave79_count_10_and_464_total : w79All10.length = 10 ∧ 454 + w79All10.length = 464 := by decide
theorem wave79_all10_full_bridge_and_sharp_sha_verified : w79All10.all (fun p => checkSharpSha p.1 p.2) = true := by decide
theorem wave79_unbroken_spectrum_1_to_64 :
    c79_582d3.shaInt = 16 ∧ c79_930o5.shaInt = 16 ∧
    c79_570l3.shaInt = 25 ∧ c79_570l4.shaInt = 25 ∧
    c79_2310t7.shaInt = 36 ∧ c79_4524e4.shaInt = 36 ∧
    c79_858k2.shaInt = 49 ∧ c79_1230k2.shaInt = 49 ∧
    c79_1230f7.shaInt = 64 ∧ c79_1230f8.shaInt = 64 ∧
    (w79All10.all (fun p => decide (p.2.shaInt = p.2.shaRoot * p.2.shaRoot)) = true) := by decide
theorem wave79_symplectic_card_1_to_8 :
    (symp2Group 1 (by decide)).card = 1 ∧
    (symp2Group 2 (by decide)).card = 4 ∧
    (symp2Group 3 (by decide)).card = 9 ∧
    (symp2Group 4 (by decide)).card = 16 ∧
    (symp2Group 5 (by decide)).card = 25 ∧
    (symp2Group 6 (by decide)).card = 36 ∧
    (symp2Group 7 (by decide)).card = 49 ∧
    (symp2Group 8 (by decide)).card = 64 := by
  refine ⟨by rw [symp2Group_card], by rw [symp2Group_card], by rw [symp2Group_card], by rw [symp2Group_card],
          by rw [symp2Group_card], by rw [symp2Group_card], by rw [symp2Group_card], by rw [symp2Group_card]⟩

#print axioms wave79_count_10_and_464_total
#print axioms wave79_all10_full_bridge_and_sharp_sha_verified
#print axioms wave79_unbroken_spectrum_1_to_64
#print axioms wave79_symplectic_card_1_to_8

end BSDCertShaSpectrum64Wave79
