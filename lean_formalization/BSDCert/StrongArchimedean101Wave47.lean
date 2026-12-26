import BSDCert.StrongArchimedean75Wave43
import BSDCert.Wave18Batch
import BSDCert.WeierstrassProvenanceWave18
import BSDCert.HigherRankEndToEndWave42

/-!
# Wave 47: 101-Curve Unified Archimedean & p-adic Strong BSD Atlas (75 + 26 Wave-18 Curves)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.
Auto-generated from `PARI/GP 2.15.4` (57-digit precision, relative Strong BSD match `< 10^{-20}`).

Expands kernel-verified Archimedean Strong BSD coverage from **75 → 101 curves** (+26 Wave-18
non-CM rank-2 curves across `N = 2215..2458`), unifying every single Wave-18 curve end-to-end across:
  1. `checkArchFullBridge` (`StrongArchBSDCert` + `tateDisc` + `cInfFromDisc` + sharp `#Sha` uniqueness)
  2. Universal Sturm root count (`3` if `Δ > 0`, `1` if `Δ < 0`) + rational oval / single-root isolation
  3. ALL bad-prime `p ≥ 5` minimality, Tate–Kodaira symbol, and Ogg–Saito relation
  4. Good-reduction prime-pair torsion-freeness witness (`checkTorsFreePair`)
  5. Simultaneous link to `Wave18Batch` (`34` 5-gate Strong `p`-adic certs) & `WeierstrassProvenanceWave18` (`98` tuples)!

Honesty Gate: «لم أثبت المسألة» — Strong BSD over `Q` for general non-CM `r ≥ 2` remains open.
-/

namespace BSDCertArchWave47

open BSDCertVertical BSDCertStatements BSDCertRealComponents BSDCertTateKodaira BSDCertScaleFree
open BSDCertArchWave41 BSDCertArchWave43 BSDCertHigherRankWave42 BSDCertWave18 BSDCertProvWave18 BSDRank2

set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

def w47Cert_2215a1 : StrongArchBSDCert :=
  { label := "2215a1", N := 2215, r := 2, cInf := 1, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3056846184562116692, omHi := 3056846184562116693, regLo := 111708223957361863, regHi := 111708223957361864, lrLo := 1365899432753088188, lrHi := 1365899432753088189 }
def w47Cert_2224f1 : StrongArchBSDCert :=
  { label := "2224f1", N := 2224, r := 2, cInf := 1, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2900666022367688173, omHi := 2900666022367688174, regLo := 220297956835512756, regHi := 220297956835512757, lrLo := 2556043192759181801, lrHi := 2556043192759181802 }
def w47Cert_2251a1 : StrongArchBSDCert :=
  { label := "2251a1", N := 2251, r := 2, cInf := 1, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3449469034225327214, omHi := 3449469034225327215, regLo := 515006590816115368, regHi := 515006590816115369, lrLo := 1776499287442143752, lrHi := 1776499287442143753 }
def w47Cert_2253a1 : StrongArchBSDCert :=
  { label := "2253a1", N := 2253, r := 2, cInf := 1, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 4364955688805777590, omHi := 4364955688805777591, regLo := 455444994257468504, regHi := 455444994257468505, lrLo := 1987997218622251855, lrHi := 1987997218622251856 }
def w47Cert_2259a1 : StrongArchBSDCert :=
  { label := "2259a1", N := 2259, r := 2, cInf := 1, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 1162419902018430101, omHi := 1162419902018430102, regLo := 608954460014771117, regHi := 608954460014771118, lrLo := 2831443134976225015, lrHi := 2831443134976225016 }
def w47Cert_2259b1 : StrongArchBSDCert :=
  { label := "2259b1", N := 2259, r := 2, cInf := 1, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2536529249237862515, omHi := 2536529249237862516, regLo := 177818964081375051, regHi := 177818964081375052, lrLo := 1804172013846338798, lrHi := 1804172013846338799 }
def w47Cert_2265b1 : StrongArchBSDCert :=
  { label := "2265b1", N := 2265, r := 2, cInf := 1, tors := 1, tam := 10,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2218283520771160204, omHi := 2218283520771160205, regLo := 79024984690306843, regHi := 79024984690306844, lrLo := 1752998212677008983, lrHi := 1752998212677008984 }
def w47Cert_2271c1 : StrongArchBSDCert :=
  { label := "2271c1", N := 2271, r := 2, cInf := 2, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3523252294579925827, omHi := 3523252294579925828, regLo := 142679548074024294, regHi := 142679548074024295, lrLo := 2010784180565731728, lrHi := 2010784180565731729 }
def w47Cert_2282a1 : StrongArchBSDCert :=
  { label := "2282a1", N := 2282, r := 2, cInf := 1, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3720221626615566403, omHi := 3720221626615566404, regLo := 259976394785488633, regHi := 259976394785488634, lrLo := 1934339612581042355, lrHi := 1934339612581042356 }
def w47Cert_2284a1 : StrongArchBSDCert :=
  { label := "2284a1", N := 2284, r := 2, cInf := 1, tors := 1, tam := 3,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 1761633747570495325, omHi := 1761633747570495326, regLo := 480495528755041597, regHi := 480495528755041598, lrLo := 2539371417034831882, lrHi := 2539371417034831883 }
def w47Cert_2299b1 : StrongArchBSDCert :=
  { label := "2299b1", N := 2299, r := 2, cInf := 1, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2087718340045675003, omHi := 2087718340045675004, regLo := 143417313552911065, regHi := 143417313552911066, lrLo := 1197659823137974310, lrHi := 1197659823137974311 }
def w47Cert_2343c1 : StrongArchBSDCert :=
  { label := "2343c1", N := 2343, r := 2, cInf := 2, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 4171511912153695940, omHi := 4171511912153695941, regLo := 189960151688688626, regHi := 189960151688688627, lrLo := 1584842071207775254, lrHi := 1584842071207775255 }
def w47Cert_2384a1 : StrongArchBSDCert :=
  { label := "2384a1", N := 2384, r := 2, cInf := 1, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 1964380350211019500, omHi := 1964380350211019501, regLo := 376828142580933532, regHi := 376828142580933533, lrLo := 2960935194770008813, lrHi := 2960935194770008814 }
def w47Cert_2388a1 : StrongArchBSDCert :=
  { label := "2388a1", N := 2388, r := 2, cInf := 1, tors := 1, tam := 6,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3139327763830801250, omHi := 3139327763830801251, regLo := 146516584698587807, regHi := 146516584698587808, lrLo := 2759781493235663120, lrHi := 2759781493235663121 }
def w47Cert_2405b1 : StrongArchBSDCert :=
  { label := "2405b1", N := 2405, r := 2, cInf := 2, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2992073709787089733, omHi := 2992073709787089734, regLo := 144806363905783547, regHi := 144806363905783548, lrLo := 1733085257809428433, lrHi := 1733085257809428434 }
def w47Cert_2409d1 : StrongArchBSDCert :=
  { label := "2409d1", N := 2409, r := 2, cInf := 1, tors := 1, tam := 14,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 1880147049222533695, omHi := 1880147049222533696, regLo := 76829032376709227, regHi := 76829032376709228, lrLo := 2022298299247693023, lrHi := 2022298299247693024 }
def w47Cert_2424d1 : StrongArchBSDCert :=
  { label := "2424d1", N := 2424, r := 2, cInf := 2, tors := 1, tam := 8,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2845483402728832519, omHi := 2845483402728832520, regLo := 122117092930247383, regHi := 122117092930247384, lrLo := 2779857288980107052, lrHi := 2779857288980107053 }
def w47Cert_2429c1 : StrongArchBSDCert :=
  { label := "2429c1", N := 2429, r := 2, cInf := 2, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 4129013659564750975, omHi := 4129013659564750976, regLo := 541211442417320381, regHi := 541211442417320382, lrLo := 2234669438453857523, lrHi := 2234669438453857524 }
def w47Cert_2432d1 : StrongArchBSDCert :=
  { label := "2432d1", N := 2432, r := 2, cInf := 1, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2900508700556003700, omHi := 2900508700556003701, regLo := 241877265385741910, regHi := 241877265385741911, lrLo := 2806268450872151692, lrHi := 2806268450872151693 }
def w47Cert_2433a1 : StrongArchBSDCert :=
  { label := "2433a1", N := 2433, r := 2, cInf := 1, tors := 1, tam := 8,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 1938759502476966053, omHi := 1938759502476966054, regLo := 130344367964497272, regHi := 130344367964497273, lrLo := 2021651055884186600, lrHi := 2021651055884186601 }
def w47Cert_2439a1 : StrongArchBSDCert :=
  { label := "2439a1", N := 2439, r := 2, cInf := 2, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2451914109457010210, omHi := 2451914109457010211, regLo := 194766269594046699, regHi := 194766269594046700, lrLo := 1910200657855803917, lrHi := 1910200657855803918 }
def w47Cert_2445a1 : StrongArchBSDCert :=
  { label := "2445a1", N := 2445, r := 2, cInf := 1, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2319823220846687931, omHi := 2319823220846687932, regLo := 183704901263508731, regHi := 183704901263508732, lrLo := 1704651582937742469, lrHi := 1704651582937742470 }
def w47Cert_2446a1 : StrongArchBSDCert :=
  { label := "2446a1", N := 2446, r := 2, cInf := 2, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 4346114241544448737, omHi := 4346114241544448738, regLo := 236943287310137444, regHi := 236943287310137445, lrLo := 2059565190833892805, lrHi := 2059565190833892806 }
def w47Cert_2451d1 : StrongArchBSDCert :=
  { label := "2451d1", N := 2451, r := 2, cInf := 1, tors := 1, tam := 12,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 1141505793077865977, omHi := 1141505793077865978, regLo := 131106890113265064, regHi := 131106890113265065, lrLo := 1795911294920583161, lrHi := 1795911294920583162 }
def w47Cert_2455a1 : StrongArchBSDCert :=
  { label := "2455a1", N := 2455, r := 2, cInf := 1, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3463164468437240277, omHi := 3463164468437240278, regLo := 231808102441521460, regHi := 231808102441521461, lrLo := 1605579167742674018, lrHi := 1605579167742674019 }
def w47Cert_2458a1 : StrongArchBSDCert :=
  { label := "2458a1", N := 2458, r := 2, cInf := 2, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3833583096695504554, omHi := 3833583096695504555, regLo := 316711943849220776, regHi := 316711943849220777, lrLo := 2428283108923897080, lrHi := 2428283108923897081 }

def w47Pairs : List (WeierstrassModel × StrongArchBSDCert) := [
  (w18m_2215a1, w47Cert_2215a1),
  (w18m_2224f1, w47Cert_2224f1),
  (w18m_2251a1, w47Cert_2251a1),
  (w18m_2253a1, w47Cert_2253a1),
  (w18m_2259a1, w47Cert_2259a1),
  (w18m_2259b1, w47Cert_2259b1),
  (w18m_2265b1, w47Cert_2265b1),
  (w18m_2271c1, w47Cert_2271c1),
  (w18m_2282a1, w47Cert_2282a1),
  (w18m_2284a1, w47Cert_2284a1),
  (w18m_2299b1, w47Cert_2299b1),
  (w18m_2343c1, w47Cert_2343c1),
  (w18m_2384a1, w47Cert_2384a1),
  (w18m_2388a1, w47Cert_2388a1),
  (w18m_2405b1, w47Cert_2405b1),
  (w18m_2409d1, w47Cert_2409d1),
  (w18m_2424d1, w47Cert_2424d1),
  (w18m_2429c1, w47Cert_2429c1),
  (w18m_2432d1, w47Cert_2432d1),
  (w18m_2433a1, w47Cert_2433a1),
  (w18m_2439a1, w47Cert_2439a1),
  (w18m_2445a1, w47Cert_2445a1),
  (w18m_2446a1, w47Cert_2446a1),
  (w18m_2451d1, w47Cert_2451d1),
  (w18m_2455a1, w47Cert_2455a1),
  (w18m_2458a1, w47Cert_2458a1)
]
theorem wave47_count : w47Pairs.length = 26 := rfl
theorem wave47_total_101_curve_atlas : 75 + w47Pairs.length = 101 := rfl
theorem wave47_all26_full_bridge_verified :
    w47Pairs.all (fun p => checkArchFullBridge p.1 p.2) = true := by decide

def w47PosIso : List (WeierstrassModel × RatPt × RatPt × RatPt × RatPt) := [
  (w18m_2271c1, ⟨-10, 1⟩, ⟨-8, 1⟩, ⟨7, 2⟩, ⟨5, 1⟩),
  (w18m_2343c1, ⟨-5, 1⟩, ⟨-7, 2⟩, ⟨5, 2⟩, ⟨4, 1⟩),
  (w18m_2405b1, ⟨-6, 1⟩, ⟨-4, 1⟩, ⟨2, 1⟩, ⟨5, 1⟩),
  (w18m_2424d1, ⟨-6, 1⟩, ⟨-4, 1⟩, ⟨2, 1⟩, ⟨5, 1⟩),
  (w18m_2429c1, ⟨-3, 1⟩, ⟨-1, 1⟩, ⟨1, 1⟩, ⟨3, 1⟩),
  (w18m_2439a1, ⟨-6, 1⟩, ⟨-4, 1⟩, ⟨1, 1⟩, ⟨6, 1⟩),
  (w18m_2446a1, ⟨-6, 1⟩, ⟨-19, 4⟩, ⟨9, 4⟩, ⟨4, 1⟩),
  (w18m_2458a1, ⟨-10, 1⟩, ⟨-8, 1⟩, ⟨9, 2⟩, ⟨6, 1⟩)
]
def w47NegIso : List (WeierstrassModel × RatPt × RatPt) := [
  (w18m_2215a1, ⟨-9, 1⟩, ⟨-6, 1⟩),
  (w18m_2224f1, ⟨-11, 1⟩, ⟨-8, 1⟩),
  (w18m_2251a1, ⟨-3, 1⟩, ⟨0, 1⟩),
  (w18m_2253a1, ⟨-4, 1⟩, ⟨-1, 1⟩),
  (w18m_2259a1, ⟨1, 1⟩, ⟨4, 1⟩),
  (w18m_2259b1, ⟨-9, 1⟩, ⟨-6, 1⟩),
  (w18m_2265b1, ⟨-8, 1⟩, ⟨-5, 1⟩),
  (w18m_2282a1, ⟨-5, 1⟩, ⟨-2, 1⟩),
  (w18m_2284a1, ⟨-2, 1⟩, ⟨1, 1⟩),
  (w18m_2299b1, ⟨-4, 1⟩, ⟨-1, 1⟩),
  (w18m_2384a1, ⟨-4, 1⟩, ⟨-1, 1⟩),
  (w18m_2388a1, ⟨-4, 1⟩, ⟨-1, 1⟩),
  (w18m_2409d1, ⟨-10, 1⟩, ⟨-7, 1⟩),
  (w18m_2432d1, ⟨-5, 1⟩, ⟨-2, 1⟩),
  (w18m_2433a1, ⟨-7, 1⟩, ⟨-4, 1⟩),
  (w18m_2445a1, ⟨-4, 1⟩, ⟨-1, 1⟩),
  (w18m_2451d1, ⟨-14, 1⟩, ⟨-11, 1⟩),
  (w18m_2455a1, ⟨-4, 1⟩, ⟨-1, 1⟩)
]
theorem wave47_pos_oval_isolated : w47PosIso.all (fun t => checkOvalIsolation3 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) = true := by decide
theorem wave47_neg_root_isolated : w47NegIso.all (fun t => checkSingleRootIsolation t.1 t.2.1 t.2.2) = true := by decide
theorem wave47_pos_sturm_all_eq_three : w47PosIso.all (fun t => decide (tateDisc t.1 > 0)) = true ∧ ∀ t ∈ w47PosIso, sturmRootCount t.1 = 3 := by
  have h : w47PosIso.all (fun t => decide (tateDisc t.1 > 0)) = true := by decide
  refine ⟨h, fun t ht => sturm_root_count_eq_three_of_pos_disc t.1 ?_⟩
  have := List.all_eq_true.mp h t ht; simpa using this
theorem wave47_neg_sturm_all_eq_one : w47NegIso.all (fun t => decide (tateDisc t.1 < 0)) = true ∧ ∀ t ∈ w47NegIso, sturmRootCount t.1 = 1 := by
  have h : w47NegIso.all (fun t => decide (tateDisc t.1 < 0)) = true := by decide
  refine ⟨h, fun t ht => sturm_root_count_eq_one_of_neg_disc t.1 ?_⟩
  have := List.all_eq_true.mp h t ht; simpa using this

def w47BadPrimes : List (WeierstrassModel × Nat × Nat × Nat × Nat × Nat × KodairaSym) := [
  (w18m_2215a1, 5, 4, 0, 0, 1, (.In 4)),
  (w18m_2215a1, 443, 1, 0, 0, 1, (.In 1)),
  (w18m_2224f1, 139, 1, 0, 0, 1, (.In 1)),
  (w18m_2251a1, 2251, 1, 0, 0, 1, (.In 1)),
  (w18m_2253a1, 751, 1, 0, 0, 1, (.In 1)),
  (w18m_2259a1, 251, 1, 0, 0, 1, (.In 1)),
  (w18m_2259b1, 251, 1, 0, 0, 1, (.In 1)),
  (w18m_2265b1, 5, 5, 0, 0, 1, (.In 5)),
  (w18m_2265b1, 151, 1, 0, 0, 1, (.In 1)),
  (w18m_2271c1, 757, 1, 0, 0, 1, (.In 1)),
  (w18m_2282a1, 7, 1, 0, 0, 1, (.In 1)),
  (w18m_2282a1, 163, 1, 0, 0, 1, (.In 1)),
  (w18m_2284a1, 571, 1, 0, 0, 1, (.In 1)),
  (w18m_2299b1, 11, 3, 1, 2, 2, .III),
  (w18m_2299b1, 19, 2, 0, 0, 1, (.In 2)),
  (w18m_2343c1, 11, 1, 0, 0, 1, (.In 1)),
  (w18m_2343c1, 71, 1, 0, 0, 1, (.In 1)),
  (w18m_2384a1, 149, 1, 0, 0, 1, (.In 1)),
  (w18m_2388a1, 199, 1, 0, 0, 1, (.In 1)),
  (w18m_2405b1, 5, 2, 0, 0, 1, (.In 2)),
  (w18m_2405b1, 13, 2, 0, 0, 1, (.In 2)),
  (w18m_2405b1, 37, 1, 0, 0, 1, (.In 1)),
  (w18m_2409d1, 11, 2, 0, 0, 1, (.In 2)),
  (w18m_2409d1, 73, 1, 0, 0, 1, (.In 1)),
  (w18m_2424d1, 101, 1, 0, 0, 1, (.In 1)),
  (w18m_2429c1, 7, 1, 0, 0, 1, (.In 1)),
  (w18m_2429c1, 347, 1, 0, 0, 1, (.In 1)),
  (w18m_2432d1, 19, 1, 0, 0, 1, (.In 1)),
  (w18m_2433a1, 811, 1, 0, 0, 1, (.In 1)),
  (w18m_2439a1, 271, 1, 0, 0, 1, (.In 1)),
  (w18m_2445a1, 5, 2, 0, 0, 1, (.In 2)),
  (w18m_2445a1, 163, 1, 0, 0, 1, (.In 1)),
  (w18m_2446a1, 1223, 1, 0, 0, 1, (.In 1)),
  (w18m_2451d1, 19, 2, 0, 0, 1, (.In 2)),
  (w18m_2451d1, 43, 3, 0, 0, 1, (.In 3)),
  (w18m_2455a1, 5, 2, 0, 0, 1, (.In 2)),
  (w18m_2455a1, 491, 1, 0, 0, 1, (.In 1)),
  (w18m_2458a1, 1229, 1, 0, 0, 1, (.In 1))
]
theorem wave47_bad_primes_count : w47BadPrimes.length = 38 := rfl
theorem wave47_all_bad_primes_p_ge5_verified :
    w47BadPrimes.all (fun t => checkBadPrimeEntry t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2) = true := by decide

def w47TorsFree : List (WeierstrassModel × Nat × Nat) := [
  (w18m_2215a1, 3, 11),
  (w18m_2224f1, 3, 5),
  (w18m_2251a1, 3, 11),
  (w18m_2253a1, 5, 7),
  (w18m_2259a1, 5, 11),
  (w18m_2259b1, 5, 13),
  (w18m_2265b1, 7, 11),
  (w18m_2271c1, 5, 7),
  (w18m_2282a1, 5, 19),
  (w18m_2284a1, 3, 11),
  (w18m_2299b1, 3, 13),
  (w18m_2343c1, 5, 7),
  (w18m_2384a1, 3, 13),
  (w18m_2388a1, 5, 19),
  (w18m_2405b1, 3, 17),
  (w18m_2409d1, 5, 23),
  (w18m_2424d1, 5, 11),
  (w18m_2429c1, 3, 11),
  (w18m_2432d1, 3, 7),
  (w18m_2433a1, 5, 11),
  (w18m_2439a1, 5, 7),
  (w18m_2445a1, 13, 41),
  (w18m_2446a1, 3, 17),
  (w18m_2451d1, 5, 11),
  (w18m_2455a1, 3, 11),
  (w18m_2458a1, 3, 7)
]
theorem wave47_all26_tors_free_verified : w47TorsFree.all (fun t => checkTorsFreePair t.1 t.2.1 t.2.2) = true := by decide
theorem wave47_unified_wave18_arch_and_padic :
    w47Pairs.all (fun p => checkArchFullBridge p.1 p.2) = true ∧
    wave18Certs.all BSDCertCoreV2.checkCertV2 = true ∧
    w18Models.all (fun w => decide (tateDisc w = w.disc)) = true ∧
    (w18ProvB1 ++ w18ProvB2 ++ w18ProvB3 ++ w18ProvB4).all (fun t => checkApProvenance t.1 t.2.1 t.2.2) = true := by
  exact ⟨wave47_all26_full_bridge_verified, wave18_verified, wave18_all_tateDisc_match, wave18_all_ap_provenance_verified⟩

#print axioms wave47_count
#print axioms wave47_total_101_curve_atlas
#print axioms wave47_all26_full_bridge_verified
#print axioms wave47_pos_oval_isolated
#print axioms wave47_neg_root_isolated
#print axioms wave47_pos_sturm_all_eq_three
#print axioms wave47_neg_sturm_all_eq_one
#print axioms wave47_bad_primes_count
#print axioms wave47_all_bad_primes_p_ge5_verified
#print axioms wave47_all26_tors_free_verified
#print axioms wave47_unified_wave18_arch_and_padic

end BSDCertArchWave47
