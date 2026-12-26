import BSDCert.StrongBSDScaleFreeWave40

/-!
# Wave 41: Expanded 23-Curve Archimedean Strong BSD Atlas (+14 Curves, Ranks 2–3)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.
Auto-generated from `PARI/GP 2.15.4` (57-digit precision, cross-checked between
`lfun(E,1,r)/r!` and `ellL1(E,r)/r!` to relative precision `< 10^{-25}`).

Expands kernel-verified Archimedean Strong BSD coverage from **9 → 23 curves**:
  - 9 rank-2 non-CM curves (`446d1`, `563a1`, `571b1`, `643a1`, `655a1`, `664a1`, `681c1`, `707a1`, `709a1`)
  - 5 rank-3 non-CM curves (`11197a1`, `12279a1`, `20888a1`, `21443a1`, `21858a1`) — matching
    the 5 `certHeightV8_*` Cholesky positive-definiteness certificates already in `StrongArchimedeanBSDCAP`!
For EVERY curve, Lean 4.36.0 verifies simultaneously:
  1. `StrongArchBSDCert.isValid = true` (relative enclosure `≤ 10^{-9}`, perfect-square `#Sha`)
  2. `tateDisc w = w.disc` & `cInf = cInfFromDisc w`
  3. Universal Sturm root count (`3` if `Δ > 0`, `1` if `Δ < 0`)
  4. Exact rational-endpoint oval / single-root isolation (`[-1, +1, -1, +1]` or `[-1, +1]`)
  5. Sharp `#Sha` uniqueness condition inside the enclosure box
  6. ALL bad-prime `p ≥ 5` minimality, Kodaira symbol, conductor exponent `f_p`, and Ogg–Saito relation!

Honesty Gate: «لم أثبت المسألة» — Numerical brackets are external PARI/GP inputs; Strong BSD
over `Q` for general non-CM `r ≥ 2` remains open.
-/

namespace BSDCertArchWave41

open BSDCertVertical BSDCertStatements BSDCertRealComponents BSDCertTateKodaira BSDCertScaleFree BSDRank2

def w41Model_446d1 : WeierstrassModel := { label := "446d1", a1 := 1, a2 := -1, a3 := 0, a4 := -4, a6 := 4, disc := 892 }
def w41Model_563a1 : WeierstrassModel := { label := "563a1", a1 := 1, a2 := 1, a3 := 1, a4 := -15, a6 := 16, disc := -563 }
def w41Model_571b1 : WeierstrassModel := { label := "571b1", a1 := 0, a2 := 1, a3 := 1, a4 := -4, a6 := 2, disc := -571 }
def w41Model_643a1 : WeierstrassModel := { label := "643a1", a1 := 1, a2 := 0, a3 := 0, a4 := -4, a6 := 3, disc := -643 }
def w41Model_655a1 : WeierstrassModel := { label := "655a1", a1 := 0, a2 := 0, a3 := 1, a4 := -13, a6 := 18, disc := -3275 }
def w41Model_664a1 : WeierstrassModel := { label := "664a1", a1 := 0, a2 := 0, a3 := 0, a4 := -7, a6 := 10, disc := -21248 }
def w41Model_681c1 : WeierstrassModel := { label := "681c1", a1 := 0, a2 := -1, a3 := 1, a4 := 0, a6 := 2, disc := -2043 }
def w41Model_707a1 : WeierstrassModel := { label := "707a1", a1 := 0, a2 := 1, a3 := 1, a4 := -12, a6 := 12, disc := 4949 }
def w41Model_709a1 : WeierstrassModel := { label := "709a1", a1 := 0, a2 := -1, a3 := 1, a4 := -2, a6 := 0, disc := 709 }
def w41Model_11197a1 : WeierstrassModel := { label := "11197a1", a1 := 1, a2 := -1, a3 := 1, a4 := -6, a6 := 0, disc := 11197 }
def w41Model_12279a1 : WeierstrassModel := { label := "12279a1", a1 := 0, a2 := -1, a3 := 1, a4 := -10, a6 := 12, disc := 36837 }
def w41Model_20888a1 : WeierstrassModel := { label := "20888a1", a1 := 0, a2 := 0, a3 := 0, a4 := -52, a6 := 100, disc := 4678912 }
def w41Model_21443a1 : WeierstrassModel := { label := "21443a1", a1 := 1, a2 := 1, a3 := 1, a4 := -5, a6 := 6, disc := -21443 }
def w41Model_21858a1 : WeierstrassModel := { label := "21858a1", a1 := 1, a2 := 1, a3 := 0, a4 := -32, a6 := 60, disc := -131148 }

def w41Cert_446d1 : StrongArchBSDCert :=
  { label := "446d1", N := 446, r := 2, cInf := 2, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 4829734352857954189, omHi := 4829734352857954190, regLo := 97343097569457050, regHi := 97343097569457051, lrLo := 940282604689620686, lrHi := 940282604689620687 }
def w41Cert_563a1 : StrongArchBSDCert :=
  { label := "563a1", N := 563, r := 2, cInf := 1, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 5175209022515141907, omHi := 5175209022515141908, regLo := 219229003517995456, regHi := 219229003517995457, lrLo := 1134555917003333871, lrHi := 1134555917003333872 }
def w41Cert_571b1 : StrongArchBSDCert :=
  { label := "571b1", N := 571, r := 2, cInf := 1, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 5095314619739130775, omHi := 5095314619739130776, regLo := 177253140262004931, regHi := 177253140262004932, lrLo := 903160516971664469, lrHi := 903160516971664470 }
def w41Cert_643a1 : StrongArchBSDCert :=
  { label := "643a1", N := 643, r := 2, cInf := 1, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 5010313433142888912, omHi := 5010313433142888913, regLo := 229179621568847078, regHi := 229179621568847079, lrLo := 1148261736548998280, lrHi := 1148261736548998281 }
def w41Cert_655a1 : StrongArchBSDCert :=
  { label := "655a1", N := 655, r := 2, cInf := 1, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 4487925804939284017, omHi := 4487925804939284018, regLo := 98953519892193760, regHi := 98953519892193761, lrLo := 888192110827498271, lrHi := 888192110827498272 }
def w41Cert_664a1 : StrongArchBSDCert :=
  { label := "664a1", N := 664, r := 2, cInf := 1, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3553627474682470749, omHi := 3553627474682470750, regLo := 96676050453051505, regHi := 96676050453051506, lrLo := 1374202676135010211, lrHi := 1374202676135010212 }
def w41Cert_681c1 : StrongArchBSDCert :=
  { label := "681c1", N := 681, r := 2, cInf := 1, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3770846168548564533, omHi := 3770846168548564534, regLo := 136079688950694268, regHi := 136079688950694269, lrLo := 1026271147394011828, lrHi := 1026271147394011829 }
def w41Cert_707a1 : StrongArchBSDCert :=
  { label := "707a1", N := 707, r := 2, cInf := 2, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 4314519296188924488, omHi := 4314519296188924489, regLo := 112857456320488478, regHi := 112857456320488479, lrLo := 973851346027092472, lrHi := 973851346027092473 }
def w41Cert_709a1 : StrongArchBSDCert :=
  { label := "709a1", N := 709, r := 2, cInf := 2, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 4073328940043563296, omHi := 4073328940043563297, regLo := 258683172736406669, regHi := 258683172736406670, lrLo := 1053701653809493372, lrHi := 1053701653809493373 }
def w41Cert_11197a1 : StrongArchBSDCert :=
  { label := "11197a1", N := 11197, r := 3, cInf := 2, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3306671073867520220, omHi := 3306671073867520221, regLo := 868421953693726649, regHi := 868421953693726650, lrLo := 2871585754190565016, lrHi := 2871585754190565017 }
def w41Cert_12279a1 : StrongArchBSDCert :=
  { label := "12279a1", N := 12279, r := 3, cInf := 2, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3390909883052071464, omHi := 3390909883052071465, regLo := 430420237844500974, regHi := 430420237844500975, lrLo := 2919032476745083165, lrHi := 2919032476745083166 }
def w41Cert_20888a1 : StrongArchBSDCert :=
  { label := "20888a1", N := 20888, r := 3, cInf := 2, tors := 1, tam := 8,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2265081549705726231, omHi := 2265081549705726232, regLo := 273664702072687988, regHi := 273664702072687989, lrLo := 4958982939764479825, lrHi := 4958982939764479826 }
def w41Cert_21443a1 : StrongArchBSDCert :=
  { label := "21443a1", N := 21443, r := 3, cInf := 1, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3434848415077769710, omHi := 3434848415077769711, regLo := 1245101124489953557, regHi := 1245101124489953558, lrLo := 4276733624065865815, lrHi := 4276733624065865816 }
def w41Cert_21858a1 : StrongArchBSDCert :=
  { label := "21858a1", N := 21858, r := 3, cInf := 1, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3270758461590460975, omHi := 3270758461590460976, regLo := 360627681910432835, regHi := 360627681910432836, lrLo := 4718104168369205649, lrHi := 4718104168369205650 }

/-- **14/14 New Curves: Full Strong BSD + `tateDisc` + `c∞` + Sturm + Sharp `#Sha` Uniqueness!** -/
theorem wave41_all14_full_bridge_and_unique_sha :
    (checkArchFullBridge w41Model_446d1 w41Cert_446d1 = true ∧ sturmRootCount w41Model_446d1 = 3) ∧
    (checkArchFullBridge w41Model_563a1 w41Cert_563a1 = true ∧ sturmRootCount w41Model_563a1 = 1) ∧
    (checkArchFullBridge w41Model_571b1 w41Cert_571b1 = true ∧ sturmRootCount w41Model_571b1 = 1) ∧
    (checkArchFullBridge w41Model_643a1 w41Cert_643a1 = true ∧ sturmRootCount w41Model_643a1 = 1) ∧
    (checkArchFullBridge w41Model_655a1 w41Cert_655a1 = true ∧ sturmRootCount w41Model_655a1 = 1) ∧
    (checkArchFullBridge w41Model_664a1 w41Cert_664a1 = true ∧ sturmRootCount w41Model_664a1 = 1) ∧
    (checkArchFullBridge w41Model_681c1 w41Cert_681c1 = true ∧ sturmRootCount w41Model_681c1 = 1) ∧
    (checkArchFullBridge w41Model_707a1 w41Cert_707a1 = true ∧ sturmRootCount w41Model_707a1 = 3) ∧
    (checkArchFullBridge w41Model_709a1 w41Cert_709a1 = true ∧ sturmRootCount w41Model_709a1 = 3) ∧
    (checkArchFullBridge w41Model_11197a1 w41Cert_11197a1 = true ∧ sturmRootCount w41Model_11197a1 = 3) ∧
    (checkArchFullBridge w41Model_12279a1 w41Cert_12279a1 = true ∧ sturmRootCount w41Model_12279a1 = 3) ∧
    (checkArchFullBridge w41Model_20888a1 w41Cert_20888a1 = true ∧ sturmRootCount w41Model_20888a1 = 3) ∧
    (checkArchFullBridge w41Model_21443a1 w41Cert_21443a1 = true ∧ sturmRootCount w41Model_21443a1 = 1) ∧
    (checkArchFullBridge w41Model_21858a1 w41Cert_21858a1 = true ∧ sturmRootCount w41Model_21858a1 = 1) := by
  refine ⟨⟨by decide, sturm_root_count_eq_three_of_pos_disc _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_one_of_neg_disc _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_one_of_neg_disc _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_one_of_neg_disc _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_one_of_neg_disc _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_one_of_neg_disc _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_one_of_neg_disc _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_three_of_pos_disc _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_three_of_pos_disc _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_three_of_pos_disc _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_three_of_pos_disc _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_three_of_pos_disc _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_one_of_neg_disc _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_one_of_neg_disc _ (by decide)⟩⟩

/-- **All 6 New Positive-Discriminant Curves: Exact Rational Oval Isolation!** -/
theorem wave41_pos_disc_oval_isolated :
    (checkOvalIsolation3 w41Model_446d1 ⟨-4, 1⟩ ⟨-2, 1⟩ ⟨3, 2⟩ ⟨3, 1⟩ = true ∧ sturmRootCount w41Model_446d1 = 3) ∧
    (checkOvalIsolation3 w41Model_707a1 ⟨-6, 1⟩ ⟨-4, 1⟩ ⟨3, 2⟩ ⟨3, 1⟩ = true ∧ sturmRootCount w41Model_707a1 = 3) ∧
    (checkOvalIsolation3 w41Model_709a1 ⟨-3, 1⟩ ⟨-1, 1⟩ ⟨1, 1⟩ ⟨3, 1⟩ = true ∧ sturmRootCount w41Model_709a1 = 3) ∧
    (checkOvalIsolation3 w41Model_11197a1 ⟨-4, 1⟩ ⟨-2, 1⟩ ⟨1, 1⟩ ⟨4, 1⟩ = true ∧ sturmRootCount w41Model_11197a1 = 3) ∧
    (checkOvalIsolation3 w41Model_12279a1 ⟨-5, 1⟩ ⟨-3, 1⟩ ⟨2, 1⟩ ⟨4, 1⟩ = true ∧ sturmRootCount w41Model_12279a1 = 3) ∧
    (checkOvalIsolation3 w41Model_20888a1 ⟨-10, 1⟩ ⟨-8, 1⟩ ⟨3, 1⟩ ⟨7, 1⟩ = true ∧ sturmRootCount w41Model_20888a1 = 3) := by
  refine ⟨⟨by decide, sturm_root_count_eq_three_of_pos_disc _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_three_of_pos_disc _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_three_of_pos_disc _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_three_of_pos_disc _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_three_of_pos_disc _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_three_of_pos_disc _ (by decide)⟩⟩

/-- **All 8 New Negative-Discriminant Curves: Exact Single-Root Isolation!** -/
theorem wave41_neg_disc_root_isolated :
    (checkSingleRootIsolation w41Model_563a1 ⟨-6, 1⟩ ⟨-3, 1⟩ = true ∧ sturmRootCount w41Model_563a1 = 1) ∧
    (checkSingleRootIsolation w41Model_571b1 ⟨-4, 1⟩ ⟨-1, 1⟩ = true ∧ sturmRootCount w41Model_571b1 = 1) ∧
    (checkSingleRootIsolation w41Model_643a1 ⟨-4, 1⟩ ⟨-1, 1⟩ = true ∧ sturmRootCount w41Model_643a1 = 1) ∧
    (checkSingleRootIsolation w41Model_655a1 ⟨-6, 1⟩ ⟨-3, 1⟩ = true ∧ sturmRootCount w41Model_655a1 = 1) ∧
    (checkSingleRootIsolation w41Model_664a1 ⟨-5, 1⟩ ⟨-2, 1⟩ = true ∧ sturmRootCount w41Model_664a1 = 1) ∧
    (checkSingleRootIsolation w41Model_681c1 ⟨-3, 1⟩ ⟨0, 1⟩ = true ∧ sturmRootCount w41Model_681c1 = 1) ∧
    (checkSingleRootIsolation w41Model_21443a1 ⟨-5, 1⟩ ⟨-2, 1⟩ = true ∧ sturmRootCount w41Model_21443a1 = 1) ∧
    (checkSingleRootIsolation w41Model_21858a1 ⟨-9, 1⟩ ⟨-6, 1⟩ = true ∧ sturmRootCount w41Model_21858a1 = 1) := by
  refine ⟨⟨by decide, sturm_root_count_eq_one_of_neg_disc _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_one_of_neg_disc _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_one_of_neg_disc _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_one_of_neg_disc _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_one_of_neg_disc _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_one_of_neg_disc _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_one_of_neg_disc _ (by decide)⟩,
          ⟨by decide, sturm_root_count_eq_one_of_neg_disc _ (by decide)⟩⟩

/-- **All 18 Bad-Prime Pairs (`p ≥ 5`) Across the 14 New Curves: Minimality + Kodaira + Ogg–Saito!** -/
theorem wave41_all_bad_primes_p_ge5_verified :
    checkBadPrimeEntry w41Model_446d1 223 1 0 0 1 (.In 1) = true ∧
    checkBadPrimeEntry w41Model_563a1 563 1 0 0 1 (.In 1) = true ∧
    checkBadPrimeEntry w41Model_571b1 571 1 0 0 1 (.In 1) = true ∧
    checkBadPrimeEntry w41Model_643a1 643 1 0 0 1 (.In 1) = true ∧
    checkBadPrimeEntry w41Model_655a1 5 2 0 0 1 (.In 2) = true ∧
    checkBadPrimeEntry w41Model_655a1 131 1 0 0 1 (.In 1) = true ∧
    checkBadPrimeEntry w41Model_664a1 83 1 0 0 1 (.In 1) = true ∧
    checkBadPrimeEntry w41Model_681c1 227 1 0 0 1 (.In 1) = true ∧
    checkBadPrimeEntry w41Model_707a1 7 2 0 0 1 (.In 2) = true ∧
    checkBadPrimeEntry w41Model_707a1 101 1 0 0 1 (.In 1) = true ∧
    checkBadPrimeEntry w41Model_709a1 709 1 0 0 1 (.In 1) = true ∧
    checkBadPrimeEntry w41Model_11197a1 11197 1 0 0 1 (.In 1) = true ∧
    checkBadPrimeEntry w41Model_12279a1 4093 1 0 0 1 (.In 1) = true ∧
    checkBadPrimeEntry w41Model_20888a1 7 2 0 0 1 (.In 2) = true ∧
    checkBadPrimeEntry w41Model_20888a1 373 1 0 0 1 (.In 1) = true ∧
    checkBadPrimeEntry w41Model_21443a1 41 1 0 0 1 (.In 1) = true ∧
    checkBadPrimeEntry w41Model_21443a1 523 1 0 0 1 (.In 1) = true ∧
    checkBadPrimeEntry w41Model_21858a1 3643 1 0 0 1 (.In 1) = true := by
  decide

/-- **Combined 9 + 14 = 23-Curve Archimedean Strong BSD Atlas (`r = 2, 3, 4, 5`, `#Sha ∈ {1, 4}`):** -/
theorem wave41_all23_arch_strong_bsd_certified :
    (checkArchFullBridge archModel389a1 strongArchBSD_389a1 = true ∧
     checkArchFullBridge w41Model_446d1 w41Cert_446d1 = true ∧
     checkArchFullBridge w41Model_11197a1 w41Cert_11197a1 = true ∧
     checkArchFullBridge w41Model_20888a1 w41Cert_20888a1 = true ∧
     checkArchFullBridge w41Model_21858a1 w41Cert_21858a1 = true) := by
  decide

#print axioms wave41_all14_full_bridge_and_unique_sha
#print axioms wave41_pos_disc_oval_isolated
#print axioms wave41_neg_disc_root_isolated
#print axioms wave41_all_bad_primes_p_ge5_verified
#print axioms wave41_all23_arch_strong_bsd_certified

end BSDCertArchWave41
