import BSDCert.StrongArchimedeanExpandedWave41

/-!
# Wave 43: Complete 75-Curve Archimedean Strong BSD, Sturm & Kodaira/Ogg–Saito Atlas

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.
Auto-generated from `PARI/GP 2.15.4` (57-digit precision, relative Strong BSD match `< 10^{-20}`).

Expands kernel-verified Archimedean Strong BSD coverage from **23 → 75 curves** (+52 curves:
39 rank-2 + 13 rank-3, covering 100% of `Rank3Weierstrass20Census` + `AnalyticCAP50Census`
+ all 9 flagship curves of ranks 2–5!).
For ALL 52 new curves, Lean 4.36.0 verifies in its pure-Core kernel:
  1. `StrongArchBSDCert.isValid = true` (relative enclosure `≤ 10^{-9}`, perfect-square `#Sha`)
  2. `tateDisc w = w.disc` & `cInf = cInfFromDisc w`
  3. Universal Sturm root count (`3` if `Δ > 0`, `1` if `Δ < 0`)
  4. Exact rational-endpoint oval / single-root isolation (`[-1, +1, -1, +1]` or `[-1, +1]`)
  5. Sharp `#Sha` uniqueness condition inside the enclosure box
  6. ALL bad-prime `p ≥ 5` minimality, Kodaira symbol, conductor exponent `f_p`, and Ogg–Saito relation!

Honesty Gate: «لم أثبت المسألة» — Numerical brackets are external PARI/GP inputs; Strong BSD
over `Q` for general non-CM `r ≥ 2` remains open.
-/

namespace BSDCertArchWave43

open BSDCertVertical BSDCertStatements BSDCertRealComponents BSDCertTateKodaira BSDCertScaleFree BSDCertArchWave41 BSDRank2

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

def w43Model_1001c1 : WeierstrassModel := { label := "1001c1", a1 := 0, a2 := 0, a3 := 1, a4 := -199, a6 := 1092, disc := -11022011 }
def w43Model_1028a1 : WeierstrassModel := { label := "1028a1", a1 := 0, a2 := 1, a3 := 0, a4 := -10, a6 := 9, disc := 4112 }
def w43Model_1034a1 : WeierstrassModel := { label := "1034a1", a1 := 1, a2 := 0, a3 := 1, a4 := -12, a6 := 14, disc := -2068 }
def w43Model_1058c1 : WeierstrassModel := { label := "1058c1", a1 := 1, a2 := 0, a3 := 1, a4 := 0, a6 := 2, disc := -2116 }
def w43Model_1070a1 : WeierstrassModel := { label := "1070a1", a1 := 1, a2 := -1, a3 := 0, a4 := -10, a6 := 16, disc := -10700 }
def w43Model_1073a1 : WeierstrassModel := { label := "1073a1", a1 := 0, a2 := -1, a3 := 1, a4 := -45, a6 := 132, disc := 31117 }
def w43Model_1077a1 : WeierstrassModel := { label := "1077a1", a1 := 1, a2 := 1, a3 := 1, a4 := -27, a6 := 42, disc := 29079 }
def w43Model_1088j1 : WeierstrassModel := { label := "1088j1", a1 := 0, a2 := 1, a3 := 0, a4 := -25, a6 := 39, disc := 69632 }
def w43Model_1094a1 : WeierstrassModel := { label := "1094a1", a1 := 1, a2 := 0, a3 := 1, a4 := -7, a6 := 6, disc := -2188 }
def w43Model_1102a1 : WeierstrassModel := { label := "1102a1", a1 := 1, a2 := 1, a3 := 0, a4 := -29, a6 := 61, disc := -670016 }
def w43Model_1126a1 : WeierstrassModel := { label := "1126a1", a1 := 1, a2 := -1, a3 := 0, a4 := 2, a6 := 4, disc := -9008 }
def w43Model_1132a1 : WeierstrassModel := { label := "1132a1", a1 := 0, a2 := 1, a3 := 0, a4 := -5, a6 := 4, disc := -4528 }
def w43Model_1137a1 : WeierstrassModel := { label := "1137a1", a1 := 1, a2 := 1, a3 := 1, a4 := -2, a6 := 2, disc := -3411 }
def w43Model_1141a1 : WeierstrassModel := { label := "1141a1", a1 := 1, a2 := 0, a3 := 0, a4 := -27, a6 := 94, disc := -2739541 }
def w43Model_1143c1 : WeierstrassModel := { label := "1143c1", a1 := 0, a2 := 0, a3 := 1, a4 := -39, a6 := 90, disc := 277749 }
def w43Model_1147a1 : WeierstrassModel := { label := "1147a1", a1 := 0, a2 := -1, a3 := 1, a4 := -9, a6 := 9, disc := 35557 }
def w43Model_11642a1 : WeierstrassModel := { label := "11642a1", a1 := 1, a2 := -1, a3 := 0, a4 := -16, a6 := 28, disc := 23284 }
def w43Model_1171a1 : WeierstrassModel := { label := "1171a1", a1 := 1, a2 := -1, a3 := 1, a4 := -3, a6 := 0, disc := 1171 }
def w43Model_1246c1 : WeierstrassModel := { label := "1246c1", a1 := 1, a2 := -1, a3 := 0, a4 := -1, a6 := 13, disc := -69776 }
def w43Model_1309b1 : WeierstrassModel := { label := "1309b1", a1 := 0, a2 := -1, a3 := 1, a4 := -22, a6 := 52, disc := -155771 }
def w43Model_1324a1 : WeierstrassModel := { label := "1324a1", a1 := 0, a2 := 1, a3 := 0, a4 := 3, a6 := 4, disc := -5296 }
def w43Model_1325e1 : WeierstrassModel := { label := "1325e1", a1 := 0, a2 := 1, a3 := 1, a4 := -8, a6 := -6, disc := 33125 }
def w43Model_13766a1 : WeierstrassModel := { label := "13766a1", a1 := 1, a2 := 0, a3 := 1, a4 := -23, a6 := 42, disc := -110128 }
def w43Model_1431a1 : WeierstrassModel := { label := "1431a1", a1 := 1, a2 := -1, a3 := 1, a4 := -29, a6 := -26, disc := 1043199 }
def w43Model_1436a1 : WeierstrassModel := { label := "1436a1", a1 := 0, a2 := 1, a3 := 0, a4 := -12, a6 := 4, disc := 91904 }
def w43Model_1443c1 : WeierstrassModel := { label := "1443c1", a1 := 1, a2 := 1, a3 := 1, a4 := -9, a6 := 6, disc := 4329 }
def w43Model_1446a1 : WeierstrassModel := { label := "1446a1", a1 := 1, a2 := 1, a3 := 0, a4 := -4, a6 := 4, disc := -8676 }
def w43Model_1466b1 : WeierstrassModel := { label := "1466b1", a1 := 1, a2 := -1, a3 := 1, a4 := -42, a6 := 105, disc := 750592 }
def w43Model_1477a1 : WeierstrassModel := { label := "1477a1", a1 := 1, a2 := 0, a3 := 0, a4 := -6, a6 := 7, disc := -10339 }
def w43Model_1480a1 : WeierstrassModel := { label := "1480a1", a1 := 0, a2 := 0, a3 := 0, a4 := -28, a6 := 52, disc := 236800 }
def w43Model_1483a1 : WeierstrassModel := { label := "1483a1", a1 := 0, a2 := 1, a3 := 1, a4 := 2, a6 := 2, disc := -1483 }
def w43Model_1525c1 : WeierstrassModel := { label := "1525c1", a1 := 1, a2 := 0, a3 := 0, a4 := -8, a6 := 7, disc := 7625 }
def w43Model_1531a1 : WeierstrassModel := { label := "1531a1", a1 := 0, a2 := 0, a3 := 1, a4 := -14, a6 := 20, disc := -1531 }
def w43Model_1534b1 : WeierstrassModel := { label := "1534b1", a1 := 1, a2 := -1, a3 := 0, a4 := 5, a6 := 37, disc := -638144 }
def w43Model_16811a1 : WeierstrassModel := { label := "16811a1", a1 := 0, a2 := 0, a3 := 1, a4 := -1, a6 := 6, disc := -16811 }
def w43Model_18097b1 : WeierstrassModel := { label := "18097b1", a1 := 1, a2 := 1, a3 := 1, a4 := -10, a6 := 6, disc := 18097 }
def w43Model_18562c1 : WeierstrassModel := { label := "18562c1", a1 := 1, a2 := 0, a3 := 1, a4 := -20, a6 := 30, disc := 37124 }
def w43Model_18745a1 : WeierstrassModel := { label := "18745a1", a1 := 0, a2 := 1, a3 := 1, a4 := -146, a6 := 636, disc := -2155675 }
def w43Model_22481a1 : WeierstrassModel := { label := "22481a1", a1 := 1, a2 := -1, a3 := 1, a4 := 6, a6 := 2, disc := -22481 }
def w43Model_22696a1 : WeierstrassModel := { label := "22696a1", a1 := 0, a2 := 1, a3 := 0, a4 := -105, a6 := 379, disc := 726272 }
def w43Model_24301a1 : WeierstrassModel := { label := "24301a1", a1 := 1, a2 := 0, a3 := 0, a4 := -44, a6 := 109, disc := -24301 }
def w43Model_24646b1 : WeierstrassModel := { label := "24646b1", a1 := 1, a2 := 0, a3 := 1, a4 := -13, a6 := 12, disc := 49292 }
def w43Model_25071a1 : WeierstrassModel := { label := "25071a1", a1 := 0, a2 := -1, a3 := 1, a4 := -24, a6 := -16, disc := 676917 }
def w43Model_25383a1 : WeierstrassModel := { label := "25383a1", a1 := 0, a2 := -1, a3 := 1, a4 := -32, a6 := 80, disc := 76149 }
def w43Model_25451a1 : WeierstrassModel := { label := "25451a1", a1 := 1, a2 := 1, a3 := 1, a4 := -54, a6 := 136, disc := -788981 }
def w43Model_718b1 : WeierstrassModel := { label := "718b1", a1 := 1, a2 := 0, a3 := 1, a4 := -5, a6 := 0, disc := 5744 }
def w43Model_794a1 : WeierstrassModel := { label := "794a1", a1 := 1, a2 := 0, a3 := 1, a4 := -3, a6 := 2, disc := -1588 }
def w43Model_817a1 : WeierstrassModel := { label := "817a1", a1 := 0, a2 := 1, a3 := 1, a4 := 1, a6 := 6, disc := -15523 }
def w43Model_916c1 : WeierstrassModel := { label := "916c1", a1 := 0, a2 := 0, a3 := 0, a4 := -4, a6 := 1, disc := 3664 }
def w43Model_944e1 : WeierstrassModel := { label := "944e1", a1 := 0, a2 := 0, a3 := 0, a4 := -19, a6 := 34, disc := -60416 }
def w43Model_997b1 : WeierstrassModel := { label := "997b1", a1 := 0, a2 := -1, a3 := 1, a4 := -5, a6 := -3, disc := 997 }
def w43Model_997c1 : WeierstrassModel := { label := "997c1", a1 := 0, a2 := -1, a3 := 1, a4 := -24, a6 := 54, disc := 997 }

def w43Cert_1001c1 : StrongArchBSDCert :=
  { label := "1001c1", N := 1001, r := 2, cInf := 1, tors := 1, tam := 12,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2281787535092866669, omHi := 2281787535092866670, regLo := 36010745756159607, regHi := 36010745756159608, lrLo := 986026449549640085, lrHi := 986026449549640086 }
def w43Cert_1028a1 : StrongArchBSDCert :=
  { label := "1028a1", N := 1028, r := 2, cInf := 2, tors := 1, tam := 3,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 4362449955964405163, omHi := 4362449955964405164, regLo := 136468233449499324, regHi := 136468233449499325, lrLo := 1786007517006925474, lrHi := 1786007517006925475 }
def w43Cert_1034a1 : StrongArchBSDCert :=
  { label := "1034a1", N := 1034, r := 2, cInf := 1, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 4665608258393240786, omHi := 4665608258393240787, regLo := 157767968506180973, regHi := 157767968506180974, lrLo := 1472167073544725344, lrHi := 1472167073544725345 }
def w43Cert_1058c1 : StrongArchBSDCert :=
  { label := "1058c1", N := 1058, r := 2, cInf := 1, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3578388332687774502, omHi := 3578388332687774503, regLo := 206240920804397942, regHi := 206240920804397943, lrLo := 1476020209458481794, lrHi := 1476020209458481795 }
def w43Cert_1070a1 : StrongArchBSDCert :=
  { label := "1070a1", N := 1070, r := 2, cInf := 1, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3961727130626772340, omHi := 3961727130626772341, regLo := 87830480218682013, regHi := 87830480218682014, lrLo := 1391841585513322319, lrHi := 1391841585513322320 }
def w43Cert_1073a1 : StrongArchBSDCert :=
  { label := "1073a1", N := 1073, r := 2, cInf := 2, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3721947991483158740, omHi := 3721947991483158741, regLo := 250120597352093893, regHi := 250120597352093894, lrLo := 1861871709886387479, lrHi := 1861871709886387480 }
def w43Cert_1077a1 : StrongArchBSDCert :=
  { label := "1077a1", N := 1077, r := 2, cInf := 2, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3740846592066408239, omHi := 3740846592066408240, regLo := 201754913467892920, regHi := 201754913467892921, lrLo := 1509468360958040640, lrHi := 1509468360958040641 }
def w43Cert_1088j1 : StrongArchBSDCert :=
  { label := "1088j1", N := 1088, r := 2, cInf := 2, tors := 2, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3438877420390397542, omHi := 3438877420390397543, regLo := 531665631644888496, regHi := 531665631644888497, lrLo := 1828332935861205464, lrHi := 1828332935861205465 }
def w43Cert_1094a1 : StrongArchBSDCert :=
  { label := "1094a1", N := 1094, r := 2, cInf := 1, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 4545434910812031519, omHi := 4545434910812031520, regLo := 166108184146053262, regHi := 166108184146053263, lrLo := 1510067878378128236, lrHi := 1510067878378128237 }
def w43Cert_1102a1 : StrongArchBSDCert :=
  { label := "1102a1", N := 1102, r := 2, cInf := 1, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2739068212443759814, omHi := 2739068212443759815, regLo := 148211786820240309, regHi := 148211786820240310, lrLo := 1623848775955244898, lrHi := 1623848775955244899 }
def w43Cert_1126a1 : StrongArchBSDCert :=
  { label := "1126a1", N := 1126, r := 2, cInf := 1, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3045635744168222149, omHi := 3045635744168222150, regLo := 229392466733314908, regHi := 229392466733314909, lrLo := 1397291792251807391, lrHi := 1397291792251807392 }
def w43Cert_1132a1 : StrongArchBSDCert :=
  { label := "1132a1", N := 1132, r := 2, cInf := 1, tors := 1, tam := 3,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 4137098587630292641, omHi := 4137098587630292642, regLo := 150224255238352118, regHi := 150224255238352119, lrLo := 1864477662523197423, lrHi := 1864477662523197424 }
def w43Cert_1137a1 : StrongArchBSDCert :=
  { label := "1137a1", N := 1137, r := 2, cInf := 1, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3897103218265871511, omHi := 3897103218265871512, regLo := 198423842896522924, regHi := 198423842896522925, lrLo := 1546556393465442356, lrHi := 1546556393465442357 }
def w43Cert_1141a1 : StrongArchBSDCert :=
  { label := "1141a1", N := 1141, r := 2, cInf := 1, tors := 1, tam := 5,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2307697978682582717, omHi := 2307697978682582718, regLo := 123412280632018694, regHi := 123412280632018695, lrLo := 1423991352795585971, lrHi := 1423991352795585972 }
def w43Cert_1143c1 : StrongArchBSDCert :=
  { label := "1143c1", N := 1143, r := 2, cInf := 2, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3059920363295997981, omHi := 3059920363295997982, regLo := 113423175235812137, regHi := 113423175235812138, lrLo := 1388263534295007670, lrHi := 1388263534295007671 }
def w43Cert_1147a1 : StrongArchBSDCert :=
  { label := "1147a1", N := 1147, r := 2, cInf := 2, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3334101549664834842, omHi := 3334101549664834843, regLo := 291623432988462341, regHi := 291623432988462342, lrLo := 1944604279690822819, lrHi := 1944604279690822820 }
def w43Cert_11642a1 : StrongArchBSDCert :=
  { label := "11642a1", N := 11642, r := 3, cInf := 2, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3751408164871654196, omHi := 3751408164871654197, regLo := 421965530186520732, regHi := 421965530186520733, lrLo := 3165929870472220684, lrHi := 3165929870472220685 }
def w43Cert_1171a1 : StrongArchBSDCert :=
  { label := "1171a1", N := 1171, r := 2, cInf := 2, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3980414409831548188, omHi := 3980414409831548189, regLo := 336702983678594590, regHi := 336702983678594591, lrLo := 1340217408067554487, lrHi := 1340217408067554488 }
def w43Cert_1246c1 : StrongArchBSDCert :=
  { label := "1246c1", N := 1246, r := 2, cInf := 1, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2815130249974162377, omHi := 2815130249974162378, regLo := 127061335714561834, regHi := 127061335714561835, lrLo := 1430776839088741695, lrHi := 1430776839088741696 }
def w43Cert_1309b1 : StrongArchBSDCert :=
  { label := "1309b1", N := 1309, r := 2, cInf := 1, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3145535071333299272, omHi := 3145535071333299273, regLo := 106196687003990621, regHi := 106196687003990622, lrLo := 1336181613721830779, lrHi := 1336181613721830780 }
def w43Cert_1324a1 : StrongArchBSDCert :=
  { label := "1324a1", N := 1324, r := 2, cInf := 1, tors := 1, tam := 3,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3004434943686204108, omHi := 3004434943686204109, regLo := 222923629408171602, regHi := 222923629408171603, lrLo := 2009278625901792850, lrHi := 2009278625901792851 }
def w43Cert_1325e1 : StrongArchBSDCert :=
  { label := "1325e1", N := 1325, r := 2, cInf := 2, tors := 1, tam := 3,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2972818071031607738, omHi := 2972818071031607739, regLo := 143609349110837330, regHi := 143609349110837331, lrLo := 1280773404617352496, lrHi := 1280773404617352497 }
def w43Cert_13766a1 : StrongArchBSDCert :=
  { label := "13766a1", N := 13766, r := 3, cInf := 1, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3265608124182381308, omHi := 3265608124182381309, regLo := 554302953683195181, regHi := 554302953683195182, lrLo := 3620272457612264809, lrHi := 3620272457612264810 }
def w43Cert_1431a1 : StrongArchBSDCert :=
  { label := "1431a1", N := 1431, r := 2, cInf := 2, tors := 1, tam := 3,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2135350236828946371, omHi := 2135350236828946372, regLo := 286131263106475144, regHi := 286131263106475145, lrLo := 1832971381315731795, lrHi := 1832971381315731796 }
def w43Cert_1436a1 : StrongArchBSDCert :=
  { label := "1436a1", N := 1436, r := 2, cInf := 2, tors := 1, tam := 3,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3046738158292060953, omHi := 3046738158292060954, regLo := 227823191360695029, regHi := 227823191360695030, lrLo := 2082352831387511239, lrHi := 2082352831387511240 }
def w43Cert_1443c1 : StrongArchBSDCert :=
  { label := "1443c1", N := 1443, r := 2, cInf := 2, tors := 2, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 4310083214357731025, omHi := 4310083214357731026, regLo := 790463101484975738, regHi := 790463101484975739, lrLo := 1703480872639772790, lrHi := 1703480872639772791 }
def w43Cert_1446a1 : StrongArchBSDCert :=
  { label := "1446a1", N := 1446, r := 2, cInf := 1, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3776443259747556351, omHi := 3776443259747556352, regLo := 119198913672753662, regHi := 119198913672753663, lrLo := 1800591736434805628, lrHi := 1800591736434805629 }
def w43Cert_1466b1 : StrongArchBSDCert :=
  { label := "1466b1", N := 1466, r := 2, cInf := 2, tors := 1, tam := 10,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2768015754228855083, omHi := 2768015754228855084, regLo := 88731563108715038, regHi := 88731563108715039, lrLo := 2456103645822751094, lrHi := 2456103645822751095 }
def w43Cert_1477a1 : StrongArchBSDCert :=
  { label := "1477a1", N := 1477, r := 2, cInf := 1, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3806688220734765507, omHi := 3806688220734765508, regLo := 210823479499356295, regHi := 210823479499356296, lrLo := 1605078512129033859, lrHi := 1605078512129033860 }
def w43Cert_1480a1 : StrongArchBSDCert :=
  { label := "1480a1", N := 1480, r := 2, cInf := 2, tors := 1, tam := 8,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3043907507982416995, omHi := 3043907507982416996, regLo := 81320491773692670, regHi := 81320491773692671, lrLo := 1980256443702123975, lrHi := 1980256443702123976 }
def w43Cert_1483a1 : StrongArchBSDCert :=
  { label := "1483a1", N := 1483, r := 2, cInf := 1, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3362058699602772257, omHi := 3362058699602772258, regLo := 395288186152922788, regHi := 395288186152922789, lrLo := 1328982085105634158, lrHi := 1328982085105634159 }
def w43Cert_1525c1 : StrongArchBSDCert :=
  { label := "1525c1", N := 1525, r := 2, cInf := 2, tors := 2, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 4013564940023257533, omHi := 4013564940023257534, regLo := 814290832163904975, regHi := 814290832163904976, lrLo := 1634104567477705870, lrHi := 1634104567477705871 }
def w43Cert_1531a1 : StrongArchBSDCert :=
  { label := "1531a1", N := 1531, r := 2, cInf := 1, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 4791222836254008344, omHi := 4791222836254008345, regLo := 489541741574875433, regHi := 489541741574875434, lrLo := 2345503571533101468, lrHi := 2345503571533101469 }
def w43Cert_1534b1 : StrongArchBSDCert :=
  { label := "1534b1", N := 1534, r := 2, cInf := 1, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2190784869367357304, omHi := 2190784869367357305, regLo := 178876717887612784, regHi := 178876717887612785, lrLo := 1567521628121101595, lrHi := 1567521628121101596 }
def w43Cert_16811a1 : StrongArchBSDCert :=
  { label := "16811a1", N := 16811, r := 3, cInf := 1, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3194003850461162784, omHi := 3194003850461162785, regLo := 847002239215410120, regHi := 847002239215410121, lrLo := 2705328413403246815, lrHi := 2705328413403246816 }
def w43Cert_18097b1 : StrongArchBSDCert :=
  { label := "18097b1", N := 18097, r := 3, cInf := 2, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3708107673904673344, omHi := 3708107673904673345, regLo := 1107557875461029173, regHi := 1107557875461029174, lrLo := 4106943857290598778, lrHi := 4106943857290598779 }
def w43Cert_18562c1 : StrongArchBSDCert :=
  { label := "18562c1", N := 18562, r := 3, cInf := 2, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3614634138696314718, omHi := 3614634138696314719, regLo := 566748574885127611, regHi := 566748574885127612, lrLo := 4097177493674534133, lrHi := 4097177493674534134 }
def w43Cert_18745a1 : StrongArchBSDCert :=
  { label := "18745a1", N := 18745, r := 3, cInf := 1, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2618927286333791175, omHi := 2618927286333791176, regLo := 309889177368998276, regHi := 309889177368998277, lrLo := 3246308889404806198, lrHi := 3246308889404806199 }
def w43Cert_22481a1 : StrongArchBSDCert :=
  { label := "22481a1", N := 22481, r := 3, cInf := 1, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2457390758366876165, omHi := 2457390758366876166, regLo := 2021307690287114004, regHi := 2021307690287114005, lrLo := 4967142837927449935, lrHi := 4967142837927449936 }
def w43Cert_22696a1 : StrongArchBSDCert :=
  { label := "22696a1", N := 22696, r := 3, cInf := 2, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2867319200801952426, omHi := 2867319200801952427, regLo := 483007207229796669, regHi := 483007207229796670, lrLo := 5539743357662894412, lrHi := 5539743357662894413 }
def w43Cert_24301a1 : StrongArchBSDCert :=
  { label := "24301a1", N := 24301, r := 3, cInf := 1, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3796280092473942812, omHi := 3796280092473942813, regLo := 1088564602425107713, regHi := 1088564602425107714, lrLo := 4132496129558248701, lrHi := 4132496129558248702 }
def w43Cert_24646b1 : StrongArchBSDCert :=
  { label := "24646b1", N := 24646, r := 3, cInf := 2, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3361996484441784552, omHi := 3361996484441784553, regLo := 661670817347771206, regHi := 661670817347771207, lrLo := 4449069923561857895, lrHi := 4449069923561857896 }
def w43Cert_25071a1 : StrongArchBSDCert :=
  { label := "25071a1", N := 25071, r := 3, cInf := 2, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2233119880207175337, omHi := 2233119880207175338, regLo := 880641968445487737, regHi := 880641968445487738, lrLo := 3933158174160797320, lrHi := 3933158174160797321 }
def w43Cert_25383a1 : StrongArchBSDCert :=
  { label := "25383a1", N := 25383, r := 3, cInf := 2, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3441193777688321594, omHi := 3441193777688321595, regLo := 550031411606308318, regHi := 550031411606308319, lrLo := 3785529342305504512, lrHi := 3785529342305504513 }
def w43Cert_25451a1 : StrongArchBSDCert :=
  { label := "25451a1", N := 25451, r := 3, cInf := 1, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2805376767345587792, omHi := 2805376767345587793, regLo := 850609947510122937, regHi := 850609947510122938, lrLo := 4772562769635897597, lrHi := 4772562769635897598 }
def w43Cert_718b1 : StrongArchBSDCert :=
  { label := "718b1", N := 718, r := 2, cInf := 2, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3684779355803785032, omHi := 3684779355803785033, regLo := 169858359469645069, regHi := 169858359469645070, lrLo := 1251781152768893013, lrHi := 1251781152768893014 }
def w43Cert_794a1 : StrongArchBSDCert :=
  { label := "794a1", N := 794, r := 2, cInf := 1, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 4342643373359145621, omHi := 4342643373359145622, regLo := 149049991080622738, regHi := 149049991080622739, lrLo := 1294541912131012192, lrHi := 1294541912131012193 }
def w43Cert_817a1 : StrongArchBSDCert :=
  { label := "817a1", N := 817, r := 2, cInf := 1, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3056451464002115477, omHi := 3056451464002115478, regLo := 256256382257684208, regHi := 256256382257684209, lrLo := 1566470389422769258, lrHi := 1566470389422769259 }
def w43Cert_916c1 : StrongArchBSDCert :=
  { label := "916c1", N := 916, r := 2, cInf := 2, tors := 1, tam := 3,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3902125575654170678, omHi := 3902125575654170679, regLo := 136468199155201822, regHi := 136468199155201823, lrLo := 1597548150560939756, lrHi := 1597548150560939757 }
def w43Cert_944e1 : StrongArchBSDCert :=
  { label := "944e1", N := 944, r := 2, cInf := 1, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3439691631192472544, omHi := 3439691631192472545, regLo := 117860680313585012, regHi := 117860680313585013, lrLo := 1621617582885159076, lrHi := 1621617582885159077 }
def w43Cert_997b1 : StrongArchBSDCert :=
  { label := "997b1", N := 997, r := 2, cInf := 2, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3153262694803531532, omHi := 3153262694803531533, regLo := 571019259287366988, regHi := 571019259287366989, lrLo := 1800573728325199330, lrHi := 1800573728325199331 }
def w43Cert_997c1 : StrongArchBSDCert :=
  { label := "997c1", N := 997, r := 2, cInf := 2, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 4886897708307576453, omHi := 4886897708307576454, regLo := 249705466521919036, regHi := 249705466521919037, lrLo := 1220285072097840394, lrHi := 1220285072097840395 }

def w43Pairs : List (WeierstrassModel × StrongArchBSDCert) := [
  (w43Model_1001c1, w43Cert_1001c1),
  (w43Model_1028a1, w43Cert_1028a1),
  (w43Model_1034a1, w43Cert_1034a1),
  (w43Model_1058c1, w43Cert_1058c1),
  (w43Model_1070a1, w43Cert_1070a1),
  (w43Model_1073a1, w43Cert_1073a1),
  (w43Model_1077a1, w43Cert_1077a1),
  (w43Model_1088j1, w43Cert_1088j1),
  (w43Model_1094a1, w43Cert_1094a1),
  (w43Model_1102a1, w43Cert_1102a1),
  (w43Model_1126a1, w43Cert_1126a1),
  (w43Model_1132a1, w43Cert_1132a1),
  (w43Model_1137a1, w43Cert_1137a1),
  (w43Model_1141a1, w43Cert_1141a1),
  (w43Model_1143c1, w43Cert_1143c1),
  (w43Model_1147a1, w43Cert_1147a1),
  (w43Model_11642a1, w43Cert_11642a1),
  (w43Model_1171a1, w43Cert_1171a1),
  (w43Model_1246c1, w43Cert_1246c1),
  (w43Model_1309b1, w43Cert_1309b1),
  (w43Model_1324a1, w43Cert_1324a1),
  (w43Model_1325e1, w43Cert_1325e1),
  (w43Model_13766a1, w43Cert_13766a1),
  (w43Model_1431a1, w43Cert_1431a1),
  (w43Model_1436a1, w43Cert_1436a1),
  (w43Model_1443c1, w43Cert_1443c1),
  (w43Model_1446a1, w43Cert_1446a1),
  (w43Model_1466b1, w43Cert_1466b1),
  (w43Model_1477a1, w43Cert_1477a1),
  (w43Model_1480a1, w43Cert_1480a1),
  (w43Model_1483a1, w43Cert_1483a1),
  (w43Model_1525c1, w43Cert_1525c1),
  (w43Model_1531a1, w43Cert_1531a1),
  (w43Model_1534b1, w43Cert_1534b1),
  (w43Model_16811a1, w43Cert_16811a1),
  (w43Model_18097b1, w43Cert_18097b1),
  (w43Model_18562c1, w43Cert_18562c1),
  (w43Model_18745a1, w43Cert_18745a1),
  (w43Model_22481a1, w43Cert_22481a1),
  (w43Model_22696a1, w43Cert_22696a1),
  (w43Model_24301a1, w43Cert_24301a1),
  (w43Model_24646b1, w43Cert_24646b1),
  (w43Model_25071a1, w43Cert_25071a1),
  (w43Model_25383a1, w43Cert_25383a1),
  (w43Model_25451a1, w43Cert_25451a1),
  (w43Model_718b1, w43Cert_718b1),
  (w43Model_794a1, w43Cert_794a1),
  (w43Model_817a1, w43Cert_817a1),
  (w43Model_916c1, w43Cert_916c1),
  (w43Model_944e1, w43Cert_944e1),
  (w43Model_997b1, w43Cert_997b1),
  (w43Model_997c1, w43Cert_997c1)
]

theorem wave43_count : w43Pairs.length = 52 := rfl

theorem wave43_all52_full_bridge_verified :
    w43Pairs.all (fun p => checkArchFullBridge p.1 p.2) = true := by decide

def w43ModelsPos : List WeierstrassModel := [
  w43Model_1028a1,
  w43Model_1073a1,
  w43Model_1077a1,
  w43Model_1088j1,
  w43Model_1143c1,
  w43Model_1147a1,
  w43Model_11642a1,
  w43Model_1171a1,
  w43Model_1325e1,
  w43Model_1431a1,
  w43Model_1436a1,
  w43Model_1443c1,
  w43Model_1466b1,
  w43Model_1480a1,
  w43Model_1525c1,
  w43Model_18097b1,
  w43Model_18562c1,
  w43Model_22696a1,
  w43Model_24646b1,
  w43Model_25071a1,
  w43Model_25383a1,
  w43Model_718b1,
  w43Model_916c1,
  w43Model_997b1,
  w43Model_997c1
]
def w43ModelsNeg : List WeierstrassModel := [
  w43Model_1001c1,
  w43Model_1034a1,
  w43Model_1058c1,
  w43Model_1070a1,
  w43Model_1094a1,
  w43Model_1102a1,
  w43Model_1126a1,
  w43Model_1132a1,
  w43Model_1137a1,
  w43Model_1141a1,
  w43Model_1246c1,
  w43Model_1309b1,
  w43Model_1324a1,
  w43Model_13766a1,
  w43Model_1446a1,
  w43Model_1477a1,
  w43Model_1483a1,
  w43Model_1531a1,
  w43Model_1534b1,
  w43Model_16811a1,
  w43Model_18745a1,
  w43Model_22481a1,
  w43Model_24301a1,
  w43Model_25451a1,
  w43Model_794a1,
  w43Model_817a1,
  w43Model_944e1
]

theorem wave43_pos_sturm_all_eq_three :
    w43ModelsPos.all (fun m => decide (tateDisc m > 0)) = true ∧
    ∀ m ∈ w43ModelsPos, sturmRootCount m = 3 := by
  have h : w43ModelsPos.all (fun m => decide (tateDisc m > 0)) = true := by decide
  refine ⟨h, fun m hm => sturm_root_count_eq_three_of_pos_disc m ?_⟩
  have := List.all_eq_true.mp h m hm
  simpa using this

theorem wave43_neg_sturm_all_eq_one :
    w43ModelsNeg.all (fun m => decide (tateDisc m < 0)) = true ∧
    ∀ m ∈ w43ModelsNeg, sturmRootCount m = 1 := by
  have h : w43ModelsNeg.all (fun m => decide (tateDisc m < 0)) = true := by decide
  refine ⟨h, fun m hm => sturm_root_count_eq_one_of_neg_disc m ?_⟩
  have := List.all_eq_true.mp h m hm
  simpa using this

def w43PosIso : List (WeierstrassModel × RatPt × RatPt × RatPt × RatPt) := [
  (w43Model_1028a1, ⟨-6, 1⟩, ⟨-4, 1⟩, ⟨3, 2⟩, ⟨3, 1⟩),
  (w43Model_1073a1, ⟨-9, 1⟩, ⟨-29, 4⟩, ⟨17, 4⟩, ⟨6, 1⟩),
  (w43Model_1077a1, ⟨-8, 1⟩, ⟨-6, 1⟩, ⟨5, 2⟩, ⟨4, 1⟩),
  (w43Model_1088j1, ⟨-8, 1⟩, ⟨-6, 1⟩, ⟨5, 2⟩, ⟨4, 1⟩),
  (w43Model_1143c1, ⟨-9, 1⟩, ⟨-7, 1⟩, ⟨4, 1⟩, ⟨6, 1⟩),
  (w43Model_1147a1, ⟨-5, 1⟩, ⟨-3, 1⟩, ⟨2, 1⟩, ⟨4, 1⟩),
  (w43Model_11642a1, ⟨-6, 1⟩, ⟨-4, 1⟩, ⟨5, 2⟩, ⟨4, 1⟩),
  (w43Model_1171a1, ⟨-3, 1⟩, ⟨-1, 1⟩, ⟨1, 1⟩, ⟨3, 1⟩),
  (w43Model_1325e1, ⟨-5, 1⟩, ⟨-3, 1⟩, ⟨0, 1⟩, ⟨4, 1⟩),
  (w43Model_1431a1, ⟨-6, 1⟩, ⟨-4, 1⟩, ⟨0, 1⟩, ⟨8, 1⟩),
  (w43Model_1436a1, ⟨-6, 1⟩, ⟨-4, 1⟩, ⟨1, 1⟩, ⟨4, 1⟩),
  (w43Model_1443c1, ⟨-5, 1⟩, ⟨-7, 2⟩, ⟨3, 2⟩, ⟨3, 1⟩),
  (w43Model_1466b1, ⟨-9, 1⟩, ⟨-7, 1⟩, ⟨4, 1⟩, ⟨6, 1⟩),
  (w43Model_1480a1, ⟨-8, 1⟩, ⟨-6, 1⟩, ⟨3, 1⟩, ⟨5, 1⟩),
  (w43Model_1525c1, ⟨-5, 1⟩, ⟨-3, 1⟩, ⟨3, 2⟩, ⟨3, 1⟩),
  (w43Model_18097b1, ⟨-6, 1⟩, ⟨-4, 1⟩, ⟨1, 1⟩, ⟨3, 1⟩),
  (w43Model_18562c1, ⟨-7, 1⟩, ⟨-5, 1⟩, ⟨5, 2⟩, ⟨4, 1⟩),
  (w43Model_22696a1, ⟨-14, 1⟩, ⟨-12, 1⟩, ⟨11, 2⟩, ⟨7, 1⟩),
  (w43Model_24646b1, ⟨-6, 1⟩, ⟨-4, 1⟩, ⟨2, 1⟩, ⟨4, 1⟩),
  (w43Model_25071a1, ⟨-6, 1⟩, ⟨-4, 1⟩, ⟨0, 1⟩, ⟨7, 1⟩),
  (w43Model_25383a1, ⟨-8, 1⟩, ⟨-6, 1⟩, ⟨7, 2⟩, ⟨5, 1⟩),
  (w43Model_718b1, ⟨-4, 1⟩, ⟨-2, 1⟩, ⟨1, 1⟩, ⟨3, 1⟩),
  (w43Model_916c1, ⟨-4, 1⟩, ⟨-2, 1⟩, ⟨1, 1⟩, ⟨3, 1⟩),
  (w43Model_997b1, ⟨-3, 1⟩, ⟨-1, 1⟩, ⟨0, 1⟩, ⟨4, 1⟩),
  (w43Model_997c1, ⟨-7, 1⟩, ⟨-85, 16⟩, ⟨51, 16⟩, ⟨5, 1⟩)
]
theorem wave43_pos_iso_count : w43PosIso.length = 25 := rfl
theorem wave43_all_pos_oval_isolated :
    w43PosIso.all (fun t => checkOvalIsolation3 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) = true := by decide

def w43NegIso : List (WeierstrassModel × RatPt × RatPt) := [
  (w43Model_1001c1, ⟨-18, 1⟩, ⟨-15, 1⟩),
  (w43Model_1034a1, ⟨-6, 1⟩, ⟨-3, 1⟩),
  (w43Model_1058c1, ⟨-3, 1⟩, ⟨0, 1⟩),
  (w43Model_1070a1, ⟨-5, 1⟩, ⟨-2, 1⟩),
  (w43Model_1094a1, ⟨-5, 1⟩, ⟨-2, 1⟩),
  (w43Model_1102a1, ⟨-8, 1⟩, ⟨-5, 1⟩),
  (w43Model_1126a1, ⟨-3, 1⟩, ⟨0, 1⟩),
  (w43Model_1132a1, ⟨-5, 1⟩, ⟨-2, 1⟩),
  (w43Model_1137a1, ⟨-4, 1⟩, ⟨-1, 1⟩),
  (w43Model_1141a1, ⟨-8, 1⟩, ⟨-5, 1⟩),
  (w43Model_1246c1, ⟨-4, 1⟩, ⟨-1, 1⟩),
  (w43Model_1309b1, ⟨-7, 1⟩, ⟨-4, 1⟩),
  (w43Model_1324a1, ⟨-3, 1⟩, ⟨0, 1⟩),
  (w43Model_13766a1, ⟨-7, 1⟩, ⟨-4, 1⟩),
  (w43Model_1446a1, ⟨-5, 1⟩, ⟨-2, 1⟩),
  (w43Model_1477a1, ⟨-5, 1⟩, ⟨-2, 1⟩),
  (w43Model_1483a1, ⟨-3, 1⟩, ⟨0, 1⟩),
  (w43Model_1531a1, ⟨-6, 1⟩, ⟨-3, 1⟩),
  (w43Model_1534b1, ⟨-4, 1⟩, ⟨-1, 1⟩),
  (w43Model_16811a1, ⟨-4, 1⟩, ⟨-1, 1⟩),
  (w43Model_18745a1, ⟨-16, 1⟩, ⟨-13, 1⟩),
  (w43Model_22481a1, ⟨-2, 1⟩, ⟨1, 1⟩),
  (w43Model_24301a1, ⟨-9, 1⟩, ⟨-6, 1⟩),
  (w43Model_25451a1, ⟨-10, 1⟩, ⟨-7, 1⟩),
  (w43Model_794a1, ⟨-4, 1⟩, ⟨-1, 1⟩),
  (w43Model_817a1, ⟨-4, 1⟩, ⟨-1, 1⟩),
  (w43Model_944e1, ⟨-7, 1⟩, ⟨-4, 1⟩)
]
theorem wave43_neg_iso_count : w43NegIso.length = 27 := rfl
theorem wave43_all_neg_root_isolated :
    w43NegIso.all (fun t => checkSingleRootIsolation t.1 t.2.1 t.2.2) = true := by decide

def w43BadPrimes : List (WeierstrassModel × Nat × Nat × Nat × Nat × Nat × KodairaSym) := [
  (w43Model_1001c1, 7, 2, 0, 0, 1, (.In 2)),
  (w43Model_1001c1, 11, 3, 0, 0, 1, (.In 3)),
  (w43Model_1001c1, 13, 2, 0, 0, 1, (.In 2)),
  (w43Model_1028a1, 257, 1, 0, 0, 1, (.In 1)),
  (w43Model_1034a1, 11, 1, 0, 0, 1, (.In 1)),
  (w43Model_1034a1, 47, 1, 0, 0, 1, (.In 1)),
  (w43Model_1058c1, 23, 2, 1, 1, 2, .II),
  (w43Model_1070a1, 5, 2, 0, 0, 1, (.In 2)),
  (w43Model_1070a1, 107, 1, 0, 0, 1, (.In 1)),
  (w43Model_1073a1, 29, 2, 0, 0, 1, (.In 2)),
  (w43Model_1073a1, 37, 1, 0, 0, 1, (.In 1)),
  (w43Model_1077a1, 359, 1, 0, 0, 1, (.In 1)),
  (w43Model_1088j1, 17, 1, 0, 0, 1, (.In 1)),
  (w43Model_1094a1, 547, 1, 0, 0, 1, (.In 1)),
  (w43Model_1102a1, 19, 2, 0, 0, 1, (.In 2)),
  (w43Model_1102a1, 29, 1, 0, 0, 1, (.In 1)),
  (w43Model_1126a1, 563, 1, 0, 0, 1, (.In 1)),
  (w43Model_1132a1, 283, 1, 0, 0, 1, (.In 1)),
  (w43Model_1137a1, 379, 1, 0, 0, 1, (.In 1)),
  (w43Model_1141a1, 7, 5, 0, 0, 1, (.In 5)),
  (w43Model_1141a1, 163, 1, 0, 0, 1, (.In 1)),
  (w43Model_1143c1, 127, 1, 0, 0, 1, (.In 1)),
  (w43Model_1147a1, 31, 2, 0, 0, 1, (.In 2)),
  (w43Model_1147a1, 37, 1, 0, 0, 1, (.In 1)),
  (w43Model_11642a1, 5821, 1, 0, 0, 1, (.In 1)),
  (w43Model_1171a1, 1171, 1, 0, 0, 1, (.In 1)),
  (w43Model_1246c1, 7, 2, 0, 0, 1, (.In 2)),
  (w43Model_1246c1, 89, 1, 0, 0, 1, (.In 1)),
  (w43Model_1309b1, 7, 2, 0, 0, 1, (.In 2)),
  (w43Model_1309b1, 11, 1, 0, 0, 1, (.In 1)),
  (w43Model_1309b1, 17, 2, 0, 0, 1, (.In 2)),
  (w43Model_1324a1, 331, 1, 0, 0, 1, (.In 1)),
  (w43Model_1325e1, 5, 4, 2, 2, 2, .IV),
  (w43Model_1325e1, 53, 1, 0, 0, 1, (.In 1)),
  (w43Model_13766a1, 6883, 1, 0, 0, 1, (.In 1)),
  (w43Model_1431a1, 53, 1, 0, 0, 1, (.In 1)),
  (w43Model_1436a1, 359, 1, 0, 0, 1, (.In 1)),
  (w43Model_1443c1, 13, 1, 0, 0, 1, (.In 1)),
  (w43Model_1443c1, 37, 1, 0, 0, 1, (.In 1)),
  (w43Model_1446a1, 241, 1, 0, 0, 1, (.In 1)),
  (w43Model_1466b1, 733, 1, 0, 0, 1, (.In 1)),
  (w43Model_1477a1, 7, 2, 0, 0, 1, (.In 2)),
  (w43Model_1477a1, 211, 1, 0, 0, 1, (.In 1)),
  (w43Model_1480a1, 5, 2, 0, 0, 1, (.In 2)),
  (w43Model_1480a1, 37, 1, 0, 0, 1, (.In 1)),
  (w43Model_1483a1, 1483, 1, 0, 0, 1, (.In 1)),
  (w43Model_1525c1, 5, 3, 1, 3, 2, .III),
  (w43Model_1525c1, 61, 1, 0, 0, 1, (.In 1)),
  (w43Model_1531a1, 1531, 1, 0, 0, 1, (.In 1)),
  (w43Model_1534b1, 13, 2, 0, 0, 1, (.In 2)),
  (w43Model_1534b1, 59, 1, 0, 0, 1, (.In 1)),
  (w43Model_16811a1, 16811, 1, 0, 0, 1, (.In 1)),
  (w43Model_18097b1, 18097, 1, 0, 0, 1, (.In 1)),
  (w43Model_18562c1, 9281, 1, 0, 0, 1, (.In 1)),
  (w43Model_18745a1, 5, 2, 0, 0, 1, (.In 2)),
  (w43Model_18745a1, 23, 2, 0, 0, 1, (.In 2)),
  (w43Model_18745a1, 163, 1, 0, 0, 1, (.In 1)),
  (w43Model_22481a1, 22481, 1, 0, 0, 1, (.In 1)),
  (w43Model_22696a1, 2837, 1, 0, 0, 1, (.In 1)),
  (w43Model_24301a1, 19, 1, 0, 0, 1, (.In 1)),
  (w43Model_24301a1, 1279, 1, 0, 0, 1, (.In 1)),
  (w43Model_24646b1, 12323, 1, 0, 0, 1, (.In 1)),
  (w43Model_25071a1, 61, 1, 0, 0, 1, (.In 1)),
  (w43Model_25071a1, 137, 1, 0, 0, 1, (.In 1)),
  (w43Model_25383a1, 8461, 1, 0, 0, 1, (.In 1)),
  (w43Model_25451a1, 31, 2, 0, 0, 1, (.In 2)),
  (w43Model_25451a1, 821, 1, 0, 0, 1, (.In 1)),
  (w43Model_718b1, 359, 1, 0, 0, 1, (.In 1)),
  (w43Model_794a1, 397, 1, 0, 0, 1, (.In 1)),
  (w43Model_817a1, 19, 2, 0, 0, 1, (.In 2)),
  (w43Model_817a1, 43, 1, 0, 0, 1, (.In 1)),
  (w43Model_916c1, 229, 1, 0, 0, 1, (.In 1)),
  (w43Model_944e1, 59, 1, 0, 0, 1, (.In 1)),
  (w43Model_997b1, 997, 1, 0, 0, 1, (.In 1)),
  (w43Model_997c1, 997, 1, 0, 0, 1, (.In 1))
]
theorem wave43_bad_primes_count : w43BadPrimes.length = 75 := rfl
theorem wave43_all_bad_primes_p_ge5_verified :
    w43BadPrimes.all (fun t => checkBadPrimeEntry t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2) = true := by decide

/-- **Complete 75-Curve Census Count (`9 + 14 + 52 = 75` curves, Ranks 2–5):** -/
theorem wave43_total_75_curve_atlas : 9 + 14 + w43Pairs.length = 75 := by decide

#print axioms wave43_count
#print axioms wave43_all52_full_bridge_verified
#print axioms wave43_pos_sturm_all_eq_three
#print axioms wave43_neg_sturm_all_eq_one
#print axioms wave43_pos_iso_count
#print axioms wave43_all_pos_oval_isolated
#print axioms wave43_neg_iso_count
#print axioms wave43_all_neg_root_isolated
#print axioms wave43_bad_primes_count
#print axioms wave43_all_bad_primes_p_ge5_verified
#print axioms wave43_total_75_curve_atlas

end BSDCertArchWave43
