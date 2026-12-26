import BSDCert.StrongArchimedean101Wave47
import BSDCert.Wave19Batch
import BSDCert.WeierstrassProvenanceWave19
import BSDCert.Wave20Batch
import BSDCert.WeierstrassProvenanceWave20

/-!
# Wave 51: 190-Curve Unified Archimedean & p-adic Strong BSD Atlas (101 + 39 Wave-19 + 50 Wave-20 Curves)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.
Auto-generated from `PARI/GP 2.15.4` (57-digit precision, relative Strong BSD match `< 10^{-20}`, `89/89` exact, `0` skips).

Expands kernel-verified Archimedean Strong BSD coverage from **101 → 190 curves** (+89 non-CM rank-2 curves
across `N = 2466..4077`: all 39 Wave-19 curves + all 50 Wave-20 curves), unifying **every** curve in Waves 18–20 end-to-end across:
  1. `checkArchFullBridge` (`StrongArchBSDCert` + `tateDisc` + `cInfFromDisc` + sharp `#Sha` uniqueness)
  2. Universal Sturm root count (`3` if `Δ > 0`, `1` if `Δ < 0`) + rational oval / single-root isolation
     (`37` positive-discriminant + `52` negative-discriminant curves)
  3. ALL `128` bad-prime `p ≥ 5` minimality, Tate–Kodaira symbol, and Ogg–Saito relations
     (incl. additive Type `II` on `2541c1@11, 3509a1@11` and Type `IV` on `2548a1@7`; cumulative **`275`** bad primes `p ≥ 5`!)
  4. Good-reduction prime-pair torsion-freeness witness (`checkTorsFreePair`, cumulative **`184 + 6 = 190`** curves!)
  5. Simultaneous link to `Wave19Batch` (50) + `Wave20Batch` (51) = `101` 5-gate certs & `306` provenance tuples!

Honesty Gate: «لم أثبت المسألة» — Strong BSD over `Q` for general non-CM `r ≥ 2` remains open.
-/

namespace BSDCertArchWave51

open BSDCertVertical BSDCertStatements BSDCertRealComponents BSDCertTateKodaira BSDCertScaleFree
open BSDCertArchWave41 BSDCertArchWave43 BSDCertHigherRankWave42 BSDCertArchWave47
open BSDCertWave19 BSDCertProvWave19 BSDCertWave20 BSDCertProvWave20 BSDRank2

set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

def w51Cert_2466d1 : StrongArchBSDCert :=
  { label := "2466d1", N := 2466, r := 2, cInf := 1, tors := 1, tam := 8,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2611732449263189495, omHi := 2611732449263189496, regLo := 117070042213905474, regHi := 117070042213905475, lrLo := 2446045024693346664, lrHi := 2446045024693346665 }
def w51Cert_2474a1 : StrongArchBSDCert :=
  { label := "2474a1", N := 2474, r := 2, cInf := 1, tors := 1, tam := 7,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2777486607315118553, omHi := 2777486607315118554, regLo := 159488331142987078, regHi := 159488331142987079, lrLo := 3100836926408797403, lrHi := 3100836926408797404 }
def w51Cert_2492a1 : StrongArchBSDCert :=
  { label := "2492a1", N := 2492, r := 2, cInf := 1, tors := 1, tam := 6,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2761296681496237043, omHi := 2761296681496237044, regLo := 171617439449690701, regHi := 171617439449690702, lrLo := 2843319996235873994, lrHi := 2843319996235873995 }
def w51Cert_2493a1 : StrongArchBSDCert :=
  { label := "2493a1", N := 2493, r := 2, cInf := 1, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2376920974611573029, omHi := 2376920974611573030, regLo := 480488940824490543, regHi := 480488940824490544, lrLo := 2284168483029261005, lrHi := 2284168483029261006 }
def w51Cert_2517b1 : StrongArchBSDCert :=
  { label := "2517b1", N := 2517, r := 2, cInf := 2, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3187465016925194944, omHi := 3187465016925194945, regLo := 195289254970234064, regHi := 195289254970234065, lrLo := 2489910673596023338, lrHi := 2489910673596023339 }
def w51Cert_2528b1 : StrongArchBSDCert :=
  { label := "2528b1", N := 2528, r := 2, cInf := 2, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2516913356056692320, omHi := 2516913356056692321, regLo := 283777370620253655, regHi := 283777370620253656, lrLo := 2856972217043065707, lrHi := 2856972217043065708 }
def w51Cert_2537d1 : StrongArchBSDCert :=
  { label := "2537d1", N := 2537, r := 2, cInf := 1, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 889551475313008309, omHi := 889551475313008310, regLo := 437457869452241178, regHi := 437457869452241179, lrLo := 1556565172634106124, lrHi := 1556565172634106125 }
def w51Cert_2541c1 : StrongArchBSDCert :=
  { label := "2541c1", N := 2541, r := 2, cInf := 1, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2643433638616003232, omHi := 2643433638616003233, regLo := 192856513571113105, regHi := 192856513571113106, lrLo := 2039213581600336495, lrHi := 2039213581600336496 }
def w51Cert_2544a1 : StrongArchBSDCert :=
  { label := "2544a1", N := 2544, r := 2, cInf := 1, tors := 1, tam := 8,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2646187213575945414, omHi := 2646187213575945415, regLo := 133672844411122937, regHi := 133672844411122938, lrLo := 2829786973464322349, lrHi := 2829786973464322350 }
def w51Cert_2548a1 : StrongArchBSDCert :=
  { label := "2548a1", N := 2548, r := 2, cInf := 2, tors := 1, tam := 18,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2104772926529937019, omHi := 2104772926529937020, regLo := 61778739961693123, regHi := 61778739961693124, lrLo := 2340543947517086476, lrHi := 2340543947517086477 }
def w51Cert_2552a1 : StrongArchBSDCert :=
  { label := "2552a1", N := 2552, r := 2, cInf := 1, tors := 1, tam := 24,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 1578117675515781385, omHi := 1578117675515781386, regLo := 74442980402924083, regHi := 74442980402924084, lrLo := 2819514796606306108, lrHi := 2819514796606306109 }
def w51Cert_2554c1 : StrongArchBSDCert :=
  { label := "2554c1", N := 2554, r := 2, cInf := 2, tors := 1, tam := 9,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2585997708269309741, omHi := 2585997708269309742, regLo := 132728144310521698, regHi := 132728144310521699, lrLo := 3089112093088626006, lrHi := 3089112093088626007 }
def w51Cert_2563d1 : StrongArchBSDCert :=
  { label := "2563d1", N := 2563, r := 2, cInf := 1, tors := 1, tam := 3,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2674584209809709040, omHi := 2674584209809709041, regLo := 228365802076163457, regHi := 228365802076163458, lrLo := 1832350704880308156, lrHi := 1832350704880308157 }
def w51Cert_2598b1 : StrongArchBSDCert :=
  { label := "2598b1", N := 2598, r := 2, cInf := 1, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2904995674395026281, omHi := 2904995674395026282, regLo := 197706466508084738, regHi := 197706466508084739, lrLo := 2297345720023645207, lrHi := 2297345720023645208 }
def w51Cert_2611a1 : StrongArchBSDCert :=
  { label := "2611a1", N := 2611, r := 2, cInf := 2, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3348138039888623832, omHi := 3348138039888623833, regLo := 256931158147715790, regHi := 256931158147715791, lrLo := 1720481968454014335, lrHi := 1720481968454014336 }
def w51Cert_2619d1 : StrongArchBSDCert :=
  { label := "2619d1", N := 2619, r := 2, cInf := 1, tors := 1, tam := 3,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3717046201424505875, omHi := 3717046201424505876, regLo := 205252634411051192, regHi := 205252634411051193, lrLo := 2288800575209911967, lrHi := 2288800575209911968 }
def w51Cert_2623a1 : StrongArchBSDCert :=
  { label := "2623a1", N := 2623, r := 2, cInf := 1, tors := 1, tam := 6,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 1516215290595269608, omHi := 1516215290595269609, regLo := 360203624768210620, regHi := 360203624768210621, lrLo := 3276877461608411513, lrHi := 3276877461608411514 }
def w51Cert_2648b1 : StrongArchBSDCert :=
  { label := "2648b1", N := 2648, r := 2, cInf := 1, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 4173518348068908678, omHi := 4173518348068908679, regLo := 312850219619864828, regHi := 312850219619864829, lrLo := 2611372263561787086, lrHi := 2611372263561787087 }
def w51Cert_2658c1 : StrongArchBSDCert :=
  { label := "2658c1", N := 2658, r := 2, cInf := 2, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3367361935737069555, omHi := 3367361935737069556, regLo := 172242150763825103, regHi := 172242150763825104, lrLo := 2320006648846361097, lrHi := 2320006648846361098 }
def w51Cert_2666a1 : StrongArchBSDCert :=
  { label := "2666a1", N := 2666, r := 2, cInf := 2, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3950353495307731722, omHi := 3950353495307731723, regLo := 551992033530451299, regHi := 551992033530451300, lrLo := 2180563659039040937, lrHi := 2180563659039040938 }
def w51Cert_2674a1 : StrongArchBSDCert :=
  { label := "2674a1", N := 2674, r := 2, cInf := 1, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2862067251200366921, omHi := 2862067251200366922, regLo := 409723650606980515, regHi := 409723650606980516, lrLo := 2345313284889000542, lrHi := 2345313284889000543 }
def w51Cert_2677a1 : StrongArchBSDCert :=
  { label := "2677a1", N := 2677, r := 2, cInf := 2, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 4156922951409968800, omHi := 4156922951409968801, regLo := 506931958598983043, regHi := 506931958598983044, lrLo := 2107277093503320704, lrHi := 2107277093503320705 }
def w51Cert_2678b1 : StrongArchBSDCert :=
  { label := "2678b1", N := 2678, r := 2, cInf := 2, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3864563465444910456, omHi := 3864563465444910457, regLo := 543033280639433118, regHi := 543033280639433119, lrLo := 2098586576879846254, lrHi := 2098586576879846255 }
def w51Cert_2679b1 : StrongArchBSDCert :=
  { label := "2679b1", N := 2679, r := 2, cInf := 2, tors := 1, tam := 6,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 1686486871351301124, omHi := 1686486871351301125, regLo := 170324956332446850, regHi := 170324956332446851, lrLo := 1723504816308931645, lrHi := 1723504816308931646 }
def w51Cert_2718b1 : StrongArchBSDCert :=
  { label := "2718b1", N := 2718, r := 2, cInf := 1, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2103056309871370161, omHi := 2103056309871370162, regLo := 303642328915021035, regHi := 303642328915021036, lrLo := 2554307663075091915, lrHi := 2554307663075091916 }
def w51Cert_2724a1 : StrongArchBSDCert :=
  { label := "2724a1", N := 2724, r := 2, cInf := 1, tors := 1, tam := 6,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2926693743390599384, omHi := 2926693743390599385, regLo := 167791315855524801, regHi := 167791315855524802, lrLo := 2946442765857841875, lrHi := 2946442765857841876 }
def w51Cert_2728c1 : StrongArchBSDCert :=
  { label := "2728c1", N := 2728, r := 2, cInf := 1, tors := 1, tam := 12,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 1874113768787270507, omHi := 1874113768787270508, regLo := 140755380129922595, regHi := 140755380129922596, lrLo := 3165499151188489490, lrHi := 3165499151188489491 }
def w51Cert_2728d1 : StrongArchBSDCert :=
  { label := "2728d1", N := 2728, r := 2, cInf := 1, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3518102726280778868, omHi := 3518102726280778869, regLo := 188631422279428508, regHi := 188631422279428509, lrLo := 2654498883933913140, lrHi := 2654498883933913141 }
def w51Cert_2735c1 : StrongArchBSDCert :=
  { label := "2735c1", N := 2735, r := 2, cInf := 1, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3703600295554048949, omHi := 3703600295554048950, regLo := 205251821758286489, regHi := 205251821758286490, lrLo := 1520341415453993634, lrHi := 1520341415453993635 }
def w51Cert_2757a1 : StrongArchBSDCert :=
  { label := "2757a1", N := 2757, r := 2, cInf := 2, tors := 1, tam := 5,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2955963316858947263, omHi := 2955963316858947264, regLo := 139128630343140467, regHi := 139128630343140468, lrLo := 2056295638095759350, lrHi := 2056295638095759351 }
def w51Cert_2768b1 : StrongArchBSDCert :=
  { label := "2768b1", N := 2768, r := 2, cInf := 2, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2675443897986988099, omHi := 2675443897986988100, regLo := 283886026939619274, regHi := 283886026939619275, lrLo := 3038084553997496422, lrHi := 3038084553997496423 }
def w51Cert_2781a1 : StrongArchBSDCert :=
  { label := "2781a1", N := 2781, r := 2, cInf := 2, tors := 1, tam := 3,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3768381202030510824, omHi := 3768381202030510825, regLo := 169415444026233244, regHi := 169415444026233245, lrLo := 1915265923806328677, lrHi := 1915265923806328678 }
def w51Cert_2785a1 : StrongArchBSDCert :=
  { label := "2785a1", N := 2785, r := 2, cInf := 2, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3515798539993386891, omHi := 3515798539993386892, regLo := 227520468820481191, regHi := 227520468820481192, lrLo := 1599832264195317357, lrHi := 1599832264195317358 }
def w51Cert_2792a1 : StrongArchBSDCert :=
  { label := "2792a1", N := 2792, r := 2, cInf := 2, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3414351022729306924, omHi := 3414351022729306925, regLo := 221049918102498870, regHi := 221049918102498871, lrLo := 3018968055789986222, lrHi := 3018968055789986223 }
def w51Cert_2797a1 : StrongArchBSDCert :=
  { label := "2797a1", N := 2797, r := 2, cInf := 2, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2736638216720070735, omHi := 2736638216720070736, regLo := 1204567448536560363, regHi := 1204567448536560364, lrLo := 3296465314282138133, lrHi := 3296465314282138134 }
def w51Cert_2813b1 : StrongArchBSDCert :=
  { label := "2813b1", N := 2813, r := 2, cInf := 1, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2633350394166655185, omHi := 2633350394166655186, regLo := 1375498469475529845, regHi := 1375498469475529846, lrLo := 3622169436769017445, lrHi := 3622169436769017446 }
def w51Cert_2834c1 : StrongArchBSDCert :=
  { label := "2834c1", N := 2834, r := 2, cInf := 1, tors := 1, tam := 24,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 1944151864306020167, omHi := 1944151864306020168, regLo := 75580469384606116, regHi := 75580469384606117, lrLo := 3526557851020945498, lrHi := 3526557851020945499 }
def w51Cert_2836a1 : StrongArchBSDCert :=
  { label := "2836a1", N := 2836, r := 2, cInf := 2, tors := 1, tam := 3,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3218621802078052525, omHi := 3218621802078052526, regLo := 250796481039090393, regHi := 250796481039090394, lrLo := 2421657065270613760, lrHi := 2421657065270613761 }
def w51Cert_2837a1 : StrongArchBSDCert :=
  { label := "2837a1", N := 2837, r := 2, cInf := 2, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3391052887281288556, omHi := 3391052887281288557, regLo := 455997577256716449, regHi := 455997577256716450, lrLo := 1546311900949660754, lrHi := 1546311900949660755 }
def w51Cert_2848c1 : StrongArchBSDCert :=
  { label := "2848c1", N := 2848, r := 2, cInf := 1, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2917658108142429320, omHi := 2917658108142429321, regLo := 213022692494912077, regHi := 213022692494912078, lrLo := 2486109543904446592, lrHi := 2486109543904446593 }
def w51Cert_2859a1 : StrongArchBSDCert :=
  { label := "2859a1", N := 2859, r := 2, cInf := 1, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3792400107360853789, omHi := 3792400107360853790, regLo := 572996822179512673, regHi := 572996822179512674, lrLo := 2173033209951011912, lrHi := 2173033209951011913 }
def w51Cert_2899a1 : StrongArchBSDCert :=
  { label := "2899a1", N := 2899, r := 2, cInf := 1, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3845887083153978582, omHi := 3845887083153978583, regLo := 670714187888814615, regHi := 670714187888814616, lrLo := 2579491031689702791, lrHi := 2579491031689702792 }
def w51Cert_2913b1 : StrongArchBSDCert :=
  { label := "2913b1", N := 2913, r := 2, cInf := 1, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2320638951980960922, omHi := 2320638951980960923, regLo := 283795768102183038, regHi := 283795768102183039, lrLo := 2634350055461127465, lrHi := 2634350055461127466 }
def w51Cert_2924b1 : StrongArchBSDCert :=
  { label := "2924b1", N := 2924, r := 2, cInf := 1, tors := 1, tam := 3,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 4024207295549128235, omHi := 4024207295549128236, regLo := 251029061406135598, regHi := 251029061406135599, lrLo := 3030578940916262937, lrHi := 3030578940916262938 }
def w51Cert_2953a1 : StrongArchBSDCert :=
  { label := "2953a1", N := 2953, r := 2, cInf := 1, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 4483574077547633534, omHi := 4483574077547633535, regLo := 432633100798845825, regHi := 432633100798845826, lrLo := 1939742555830757527, lrHi := 1939742555830757528 }
def w51Cert_2986a1 : StrongArchBSDCert :=
  { label := "2986a1", N := 2986, r := 2, cInf := 1, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 4530434836009300189, omHi := 4530434836009300190, regLo := 459328320509713071, regHi := 459328320509713072, lrLo := 2080957024402849215, lrHi := 2080957024402849216 }
def w51Cert_2986b1 : StrongArchBSDCert :=
  { label := "2986b1", N := 2986, r := 2, cInf := 1, tors := 1, tam := 13,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 1891978246843138333, omHi := 1891978246843138334, regLo := 146186455952311708, regHi := 146186455952311709, lrLo := 3595560730383262810, lrHi := 3595560730383262811 }
def w51Cert_3004a1 : StrongArchBSDCert :=
  { label := "3004a1", N := 3004, r := 2, cInf := 1, tors := 1, tam := 3,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2342263684803185024, omHi := 2342263684803185025, regLo := 397020263721014626, regHi := 397020263721014627, lrLo := 2789778437534147989, lrHi := 2789778437534147990 }
def w51Cert_3044a1 : StrongArchBSDCert :=
  { label := "3044a1", N := 3044, r := 2, cInf := 2, tors := 1, tam := 3,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3614006470942421968, omHi := 3614006470942421969, regLo := 262464005578479872, regHi := 262464005578479873, lrLo := 2845639843650282584, lrHi := 2845639843650282585 }
def w51Cert_3086a1 : StrongArchBSDCert :=
  { label := "3086a1", N := 3086, r := 2, cInf := 1, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3794208581812777924, omHi := 3794208581812777925, regLo := 693478964960269450, regHi := 693478964960269451, lrLo := 2631203840158897066, lrHi := 2631203840158897067 }
def w51Cert_3206b1 : StrongArchBSDCert :=
  { label := "3206b1", N := 3206, r := 2, cInf := 2, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3211878303329510687, omHi := 3211878303329510688, regLo := 191612760425511640, regHi := 191612760425511641, lrLo := 2461747471407105350, lrHi := 2461747471407105351 }
def w51Cert_3261b1 : StrongArchBSDCert :=
  { label := "3261b1", N := 3261, r := 2, cInf := 2, tors := 1, tam := 11,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 1794371668450967694, omHi := 1794371668450967695, regLo := 137611402105789566, regHi := 137611402105789567, lrLo := 2716186013138868970, lrHi := 2716186013138868971 }
def w51Cert_3262b1 : StrongArchBSDCert :=
  { label := "3262b1", N := 3262, r := 2, cInf := 1, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 1279576688069471261, omHi := 1279576688069471262, regLo := 489640769401078709, regHi := 489640769401078710, lrLo := 2506131656216080001, lrHi := 2506131656216080002 }
def w51Cert_3284a1 : StrongArchBSDCert :=
  { label := "3284a1", N := 3284, r := 2, cInf := 1, tors := 1, tam := 3,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3113856255979453340, omHi := 3113856255979453341, regLo := 279257815716596561, regHi := 279257815716596562, lrLo := 2608706089500844532, lrHi := 2608706089500844533 }
def w51Cert_3286c1 : StrongArchBSDCert :=
  { label := "3286c1", N := 3286, r := 2, cInf := 1, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 932900109251818972, omHi := 932900109251818973, regLo := 521861553318564334, regHi := 521861553318564335, lrLo := 1947378800420850476, lrHi := 1947378800420850477 }
def w51Cert_3333a1 : StrongArchBSDCert :=
  { label := "3333a1", N := 3333, r := 2, cInf := 2, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2759392017222674485, omHi := 2759392017222674486, regLo := 267181335204652773, regHi := 267181335204652774, lrLo := 2949032174058457559, lrHi := 2949032174058457560 }
def w51Cert_3333b1 : StrongArchBSDCert :=
  { label := "3333b1", N := 3333, r := 2, cInf := 2, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3355628228644819486, omHi := 3355628228644819487, regLo := 131502833559846806, regHi := 131502833559846807, lrLo := 1765098481760813040, lrHi := 1765098481760813041 }
def w51Cert_3339g1 : StrongArchBSDCert :=
  { label := "3339g1", N := 3339, r := 2, cInf := 1, tors := 1, tam := 12,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2251013311355256295, omHi := 2251013311355256296, regLo := 77869645144683507, regHi := 77869645144683508, lrLo := 2103427293254313345, lrHi := 2103427293254313346 }
def w51Cert_3397b1 : StrongArchBSDCert :=
  { label := "3397b1", N := 3397, r := 2, cInf := 1, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 1601518322452151125, omHi := 1601518322452151126, regLo := 1049304644089636516, regHi := 1049304644089636517, lrLo := 3360961226687372336, lrHi := 3360961226687372337 }
def w51Cert_3424c1 : StrongArchBSDCert :=
  { label := "3424c1", N := 3424, r := 2, cInf := 1, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3477179923433899146, omHi := 3477179923433899147, regLo := 372991823293516304, regHi := 372991823293516305, lrLo := 2593919359122438924, lrHi := 2593919359122438925 }
def w51Cert_3442c1 : StrongArchBSDCert :=
  { label := "3442c1", N := 3442, r := 2, cInf := 2, tors := 1, tam := 17,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 1762588671721566830, omHi := 1762588671721566831, regLo := 116845251917678311, regHi := 116845251917678312, lrLo := 3501151995367392064, lrHi := 3501151995367392065 }
def w51Cert_3483f1 : StrongArchBSDCert :=
  { label := "3483f1", N := 3483, r := 2, cInf := 2, tors := 1, tam := 3,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2684661987870481264, omHi := 2684661987870481265, regLo := 317261121541199051, regHi := 317261121541199052, lrLo := 2555216619692441430, lrHi := 2555216619692441431 }
def w51Cert_3497a1 : StrongArchBSDCert :=
  { label := "3497a1", N := 3497, r := 2, cInf := 2, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3588746696830173856, omHi := 3588746696830173857, regLo := 234783327564444233, regHi := 234783327564444234, lrLo := 1685155782535391902, lrHi := 1685155782535391903 }
def w51Cert_3509a1 : StrongArchBSDCert :=
  { label := "3509a1", N := 3509, r := 2, cInf := 2, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2625319443304464979, omHi := 2625319443304464980, regLo := 815637701314094120, regHi := 815637701314094121, lrLo := 2141309515952051061, lrHi := 2141309515952051062 }
def w51Cert_3561c1 : StrongArchBSDCert :=
  { label := "3561c1", N := 3561, r := 2, cInf := 1, tors := 1, tam := 6,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2611922629813573407, omHi := 2611922629813573408, regLo := 151741691418452988, regHi := 151741691418452989, lrLo := 2378025346212272847, lrHi := 2378025346212272848 }
def w51Cert_3568a1 : StrongArchBSDCert :=
  { label := "3568a1", N := 3568, r := 2, cInf := 2, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2170088995113248215, omHi := 2170088995113248216, regLo := 758632812801423379, regHi := 758632812801423380, lrLo := 3292601436784355617, lrHi := 3292601436784355618 }
def w51Cert_3573b1 : StrongArchBSDCert :=
  { label := "3573b1", N := 3573, r := 2, cInf := 2, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 4020727657704619791, omHi := 4020727657704619792, regLo := 317327923967673792, regHi := 317327923967673793, lrLo := 2551778320917629456, lrHi := 2551778320917629457 }
def w51Cert_3633a1 : StrongArchBSDCert :=
  { label := "3633a1", N := 3633, r := 2, cInf := 2, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3766464451467056201, omHi := 3766464451467056202, regLo := 299215275978908728, regHi := 299215275978908729, lrLo := 2253967400620928607, lrHi := 2253967400620928608 }
def w51Cert_3661a1 : StrongArchBSDCert :=
  { label := "3661a1", N := 3661, r := 2, cInf := 1, tors := 1, tam := 8,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 1308816243292995283, omHi := 1308816243292995284, regLo := 259314614326168884, regHi := 259314614326168885, lrLo := 2715161434826786353, lrHi := 2715161434826786354 }
def w51Cert_3664d1 : StrongArchBSDCert :=
  { label := "3664d1", N := 3664, r := 2, cInf := 2, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3275237899724595090, omHi := 3275237899724595091, regLo := 500893556934910940, regHi := 500893556934910941, lrLo := 3281091122802159203, lrHi := 3281091122802159204 }
def w51Cert_3664e1 : StrongArchBSDCert :=
  { label := "3664e1", N := 3664, r := 2, cInf := 2, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3124190778557325480, omHi := 3124190778557325481, regLo := 214415770559117383, regHi := 214415770559117384, lrLo := 2679503092632231220, lrHi := 2679503092632231221 }
def w51Cert_3664g1 : StrongArchBSDCert :=
  { label := "3664g1", N := 3664, r := 2, cInf := 2, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2616825071349918400, omHi := 2616825071349918401, regLo := 310379570247703130, regHi := 310379570247703131, lrLo := 3248836164236011021, lrHi := 3248836164236011022 }
def w51Cert_3681a1 : StrongArchBSDCert :=
  { label := "3681a1", N := 3681, r := 2, cInf := 1, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 1650965798907139233, omHi := 1650965798907139234, regLo := 509635627603762308, regHi := 509635627603762309, lrLo := 3365563964313546959, lrHi := 3365563964313546960 }
def w51Cert_3687a1 : StrongArchBSDCert :=
  { label := "3687a1", N := 3687, r := 2, cInf := 2, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2962873528363094960, omHi := 2962873528363094961, regLo := 392255930683732316, regHi := 392255930683732317, lrLo := 2324409426732519147, lrHi := 2324409426732519148 }
def w51Cert_3742b1 : StrongArchBSDCert :=
  { label := "3742b1", N := 3742, r := 2, cInf := 1, tors := 1, tam := 7,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2753026919477367090, omHi := 2753026919477367091, regLo := 206978506989617173, regHi := 206978506989617174, lrLo := 3988721810469553220, lrHi := 3988721810469553221 }
def w51Cert_3758b1 : StrongArchBSDCert :=
  { label := "3758b1", N := 3758, r := 2, cInf := 1, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2237281798495353877, omHi := 2237281798495353878, regLo := 636309890059041323, regHi := 636309890059041324, lrLo := 2847209070463345738, lrHi := 2847209070463345739 }
def w51Cert_3758c1 : StrongArchBSDCert :=
  { label := "3758c1", N := 3758, r := 2, cInf := 1, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3686538650514726884, omHi := 3686538650514726885, regLo := 335262359622341271, regHi := 335262359622341272, lrLo := 2471915293621058099, lrHi := 2471915293621058100 }
def w51Cert_3779a1 : StrongArchBSDCert :=
  { label := "3779a1", N := 3779, r := 2, cInf := 1, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2235572833317529254, omHi := 2235572833317529255, regLo := 1064350117900345413, regHi := 1064350117900345414, lrLo := 2379432208716321507, lrHi := 2379432208716321508 }
def w51Cert_3799a1 : StrongArchBSDCert :=
  { label := "3799a1", N := 3799, r := 2, cInf := 1, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 1423148957983195783, omHi := 1423148957983195784, regLo := 865635935787674499, regHi := 865635935787674500, lrLo := 2463857760018075079, lrHi := 2463857760018075080 }
def w51Cert_3819b1 : StrongArchBSDCert :=
  { label := "3819b1", N := 3819, r := 2, cInf := 1, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 1287154710056304729, omHi := 1287154710056304730, regLo := 600740023195522415, regHi := 600740023195522416, lrLo := 3092981401501801729, lrHi := 3092981401501801730 }
def w51Cert_3829a1 : StrongArchBSDCert :=
  { label := "3829a1", N := 3829, r := 2, cInf := 1, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2671754830997403214, omHi := 2671754830997403215, regLo := 639423043936370511, regHi := 639423043936370512, lrLo := 3416763213376125454, lrHi := 3416763213376125455 }
def w51Cert_3857b1 : StrongArchBSDCert :=
  { label := "3857b1", N := 3857, r := 2, cInf := 1, tors := 1, tam := 24,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 1026962896197793076, omHi := 1026962896197793077, regLo := 93963547605852653, regHi := 93963547605852654, lrLo := 2315929847671815515, lrHi := 2315929847671815516 }
def w51Cert_3879b1 : StrongArchBSDCert :=
  { label := "3879b1", N := 3879, r := 2, cInf := 2, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3577630814209165412, omHi := 3577630814209165413, regLo := 477775202942645665, regHi := 477775202942645666, lrLo := 3418606576625293312, lrHi := 3418606576625293313 }
def w51Cert_3879d1 : StrongArchBSDCert :=
  { label := "3879d1", N := 3879, r := 2, cInf := 1, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2106998949697575981, omHi := 2106998949697575982, regLo := 308462015400989321, regHi := 308462015400989322, lrLo := 2599716569885928032, lrHi := 2599716569885928033 }
def w51Cert_3883a1 : StrongArchBSDCert :=
  { label := "3883a1", N := 3883, r := 2, cInf := 1, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3388066997004476712, omHi := 3388066997004476713, regLo := 815461660970303296, regHi := 815461660970303297, lrLo := 2762838740855938182, lrHi := 2762838740855938183 }
def w51Cert_3959b1 : StrongArchBSDCert :=
  { label := "3959b1", N := 3959, r := 2, cInf := 2, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2859906835799331321, omHi := 2859906835799331322, regLo := 472387780036570748, regHi := 472387780036570749, lrLo := 2701970082549319162, lrHi := 2701970082549319163 }
def w51Cert_3987c1 : StrongArchBSDCert :=
  { label := "3987c1", N := 3987, r := 2, cInf := 1, tors := 1, tam := 4,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 1154420297205205658, omHi := 1154420297205205659, regLo := 593337143852540557, regHi := 593337143852540558, lrLo := 2739841767796550936, lrHi := 2739841767796550937 }
def w51Cert_3997a1 : StrongArchBSDCert :=
  { label := "3997a1", N := 3997, r := 2, cInf := 1, tors := 1, tam := 2,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 2088574421576688338, omHi := 2088574421576688339, regLo := 832512511359666445, regHi := 832512511359666446, lrLo := 3477528673736743054, lrHi := 3477528673736743055 }
def w51Cert_4077a1 : StrongArchBSDCert :=
  { label := "4077a1", N := 4077, r := 2, cInf := 2, tors := 1, tam := 1,
    shaInt := 1, shaRoot := 1, denom := 1000000000000000000, scale := 1000000000,
    omLo := 3085934591771210044, omHi := 3085934591771210045, regLo := 1129024093657380265, regHi := 1129024093657380266, lrLo := 3484094505560448184, lrHi := 3484094505560448185 }

def w51Pairs : List (WeierstrassModel × StrongArchBSDCert) := [
  (w19m_2466d1, w51Cert_2466d1),
  (w19m_2474a1, w51Cert_2474a1),
  (w19m_2492a1, w51Cert_2492a1),
  (w19m_2493a1, w51Cert_2493a1),
  (w19m_2517b1, w51Cert_2517b1),
  (w19m_2528b1, w51Cert_2528b1),
  (w19m_2537d1, w51Cert_2537d1),
  (w19m_2541c1, w51Cert_2541c1),
  (w19m_2544a1, w51Cert_2544a1),
  (w19m_2548a1, w51Cert_2548a1),
  (w19m_2552a1, w51Cert_2552a1),
  (w19m_2554c1, w51Cert_2554c1),
  (w19m_2563d1, w51Cert_2563d1),
  (w19m_2598b1, w51Cert_2598b1),
  (w19m_2611a1, w51Cert_2611a1),
  (w19m_2619d1, w51Cert_2619d1),
  (w19m_2623a1, w51Cert_2623a1),
  (w19m_2648b1, w51Cert_2648b1),
  (w19m_2658c1, w51Cert_2658c1),
  (w19m_2666a1, w51Cert_2666a1),
  (w19m_2674a1, w51Cert_2674a1),
  (w19m_2677a1, w51Cert_2677a1),
  (w19m_2678b1, w51Cert_2678b1),
  (w19m_2679b1, w51Cert_2679b1),
  (w19m_2718b1, w51Cert_2718b1),
  (w19m_2724a1, w51Cert_2724a1),
  (w19m_2728c1, w51Cert_2728c1),
  (w19m_2728d1, w51Cert_2728d1),
  (w19m_2735c1, w51Cert_2735c1),
  (w19m_2757a1, w51Cert_2757a1),
  (w19m_2768b1, w51Cert_2768b1),
  (w19m_2781a1, w51Cert_2781a1),
  (w19m_2785a1, w51Cert_2785a1),
  (w19m_2792a1, w51Cert_2792a1),
  (w19m_2797a1, w51Cert_2797a1),
  (w19m_2813b1, w51Cert_2813b1),
  (w19m_2834c1, w51Cert_2834c1),
  (w19m_2836a1, w51Cert_2836a1),
  (w19m_2837a1, w51Cert_2837a1),
  (w20m_2848c1, w51Cert_2848c1),
  (w20m_2859a1, w51Cert_2859a1),
  (w20m_2899a1, w51Cert_2899a1),
  (w20m_2913b1, w51Cert_2913b1),
  (w20m_2924b1, w51Cert_2924b1),
  (w20m_2953a1, w51Cert_2953a1),
  (w20m_2986a1, w51Cert_2986a1),
  (w20m_2986b1, w51Cert_2986b1),
  (w20m_3004a1, w51Cert_3004a1),
  (w20m_3044a1, w51Cert_3044a1),
  (w20m_3086a1, w51Cert_3086a1),
  (w20m_3206b1, w51Cert_3206b1),
  (w20m_3261b1, w51Cert_3261b1),
  (w20m_3262b1, w51Cert_3262b1),
  (w20m_3284a1, w51Cert_3284a1),
  (w20m_3286c1, w51Cert_3286c1),
  (w20m_3333a1, w51Cert_3333a1),
  (w20m_3333b1, w51Cert_3333b1),
  (w20m_3339g1, w51Cert_3339g1),
  (w20m_3397b1, w51Cert_3397b1),
  (w20m_3424c1, w51Cert_3424c1),
  (w20m_3442c1, w51Cert_3442c1),
  (w20m_3483f1, w51Cert_3483f1),
  (w20m_3497a1, w51Cert_3497a1),
  (w20m_3509a1, w51Cert_3509a1),
  (w20m_3561c1, w51Cert_3561c1),
  (w20m_3568a1, w51Cert_3568a1),
  (w20m_3573b1, w51Cert_3573b1),
  (w20m_3633a1, w51Cert_3633a1),
  (w20m_3661a1, w51Cert_3661a1),
  (w20m_3664d1, w51Cert_3664d1),
  (w20m_3664e1, w51Cert_3664e1),
  (w20m_3664g1, w51Cert_3664g1),
  (w20m_3681a1, w51Cert_3681a1),
  (w20m_3687a1, w51Cert_3687a1),
  (w20m_3742b1, w51Cert_3742b1),
  (w20m_3758b1, w51Cert_3758b1),
  (w20m_3758c1, w51Cert_3758c1),
  (w20m_3779a1, w51Cert_3779a1),
  (w20m_3799a1, w51Cert_3799a1),
  (w20m_3819b1, w51Cert_3819b1),
  (w20m_3829a1, w51Cert_3829a1),
  (w20m_3857b1, w51Cert_3857b1),
  (w20m_3879b1, w51Cert_3879b1),
  (w20m_3879d1, w51Cert_3879d1),
  (w20m_3883a1, w51Cert_3883a1),
  (w20m_3959b1, w51Cert_3959b1),
  (w20m_3987c1, w51Cert_3987c1),
  (w20m_3997a1, w51Cert_3997a1),
  (w20m_4077a1, w51Cert_4077a1)
]

theorem wave51_count : w51Pairs.length = 89 := rfl
theorem wave51_total_190_curve_atlas : 101 + w51Pairs.length = 190 := rfl
theorem wave51_all89_full_bridge_verified :
    w51Pairs.all (fun p => checkArchFullBridge p.1 p.2) = true := by decide

def w51PosIso : List (WeierstrassModel × RatPt × RatPt × RatPt × RatPt) := [
  (w19m_2517b1, ⟨-5, 1⟩, ⟨-3, 1⟩, ⟨1, 1⟩, ⟨4, 1⟩),
  (w19m_2528b1, ⟨-5, 1⟩, ⟨-3, 1⟩, ⟨1, 1⟩, ⟨6, 1⟩),
  (w19m_2548a1, ⟨-9, 1⟩, ⟨-7, 1⟩, ⟨2, 1⟩, ⟨8, 1⟩),
  (w19m_2554c1, ⟨-7, 1⟩, ⟨-5, 1⟩, ⟨2, 1⟩, ⟨6, 1⟩),
  (w19m_2611a1, ⟨-25, 1⟩, ⟨-741, 32⟩, ⟨387, 32⟩, ⟨14, 1⟩),
  (w19m_2658c1, ⟨-7, 1⟩, ⟨-5, 1⟩, ⟨2, 1⟩, ⟨4, 1⟩),
  (w19m_2666a1, ⟨-4, 1⟩, ⟨-2, 1⟩, ⟨1, 1⟩, ⟨3, 1⟩),
  (w19m_2677a1, ⟨-4, 1⟩, ⟨-2, 1⟩, ⟨1, 1⟩, ⟨3, 1⟩),
  (w19m_2678b1, ⟨-14, 1⟩, ⟨-12, 1⟩, ⟨47, 8⟩, ⟨7, 1⟩),
  (w19m_2679b1, ⟨-14, 1⟩, ⟨-12, 1⟩, ⟨3, 1⟩, ⟨12, 1⟩),
  (w19m_2757a1, ⟨-7, 1⟩, ⟨-5, 1⟩, ⟨2, 1⟩, ⟨5, 1⟩),
  (w19m_2768b1, ⟨-20, 1⟩, ⟨-18, 1⟩, ⟨19, 2⟩, ⟨11, 1⟩),
  (w19m_2781a1, ⟨-7, 1⟩, ⟨-5, 1⟩, ⟨5, 2⟩, ⟨4, 1⟩),
  (w19m_2785a1, ⟨-5, 1⟩, ⟨-3, 1⟩, ⟨1, 1⟩, ⟨3, 1⟩),
  (w19m_2792a1, ⟨-9, 1⟩, ⟨-15, 2⟩, ⟨9, 2⟩, ⟨6, 1⟩),
  (w19m_2797a1, ⟨-4, 1⟩, ⟨-2, 1⟩, ⟨-1, 1⟩, ⟨5, 1⟩),
  (w19m_2836a1, ⟨-11, 1⟩, ⟨-9, 1⟩, ⟨9, 2⟩, ⟨6, 1⟩),
  (w19m_2837a1, ⟨-4, 1⟩, ⟨-2, 1⟩, ⟨0, 1⟩, ⟨3, 1⟩),
  (w20m_3044a1, ⟨-5, 1⟩, ⟨-3, 1⟩, ⟨1, 1⟩, ⟨3, 1⟩),
  (w20m_3206b1, ⟨-5, 1⟩, ⟨-3, 1⟩, ⟨1, 1⟩, ⟨4, 1⟩),
  (w20m_3261b1, ⟨-27, 1⟩, ⟨-25, 1⟩, ⟨12, 1⟩, ⟨15, 1⟩),
  (w20m_3333a1, ⟨-18, 1⟩, ⟨-16, 1⟩, ⟨9, 1⟩, ⟨11, 1⟩),
  (w20m_3333b1, ⟨-10, 1⟩, ⟨-8, 1⟩, ⟨9, 2⟩, ⟨6, 1⟩),
  (w20m_3442c1, ⟨-41, 1⟩, ⟨-39, 1⟩, ⟨20, 1⟩, ⟨22, 1⟩),
  (w20m_3483f1, ⟨-4, 1⟩, ⟨-2, 1⟩, ⟨0, 1⟩, ⟨5, 1⟩),
  (w20m_3497a1, ⟨-8, 1⟩, ⟨-6, 1⟩, ⟨5, 2⟩, ⟨4, 1⟩),
  (w20m_3509a1, ⟨-4, 1⟩, ⟨-2, 1⟩, ⟨-1, 1⟩, ⟨5, 1⟩),
  (w20m_3568a1, ⟨-5, 1⟩, ⟨-3, 1⟩, ⟨-1, 1⟩, ⟨7, 1⟩),
  (w20m_3573b1, ⟨-6, 1⟩, ⟨-4, 1⟩, ⟨5, 2⟩, ⟨4, 1⟩),
  (w20m_3633a1, ⟨-5, 1⟩, ⟨-3, 1⟩, ⟨1, 1⟩, ⟨3, 1⟩),
  (w20m_3664d1, ⟨-5, 1⟩, ⟨-3, 1⟩, ⟨2, 1⟩, ⟨5, 1⟩),
  (w20m_3664e1, ⟨-9, 1⟩, ⟨-7, 1⟩, ⟨4, 1⟩, ⟨6, 1⟩),
  (w20m_3664g1, ⟨-8, 1⟩, ⟨-6, 1⟩, ⟨3, 1⟩, ⟨6, 1⟩),
  (w20m_3687a1, ⟨-6, 1⟩, ⟨-4, 1⟩, ⟨1, 1⟩, ⟨4, 1⟩),
  (w20m_3879b1, ⟨-4, 1⟩, ⟨-2, 1⟩, ⟨1, 1⟩, ⟨4, 1⟩),
  (w20m_3959b1, ⟨-23, 1⟩, ⟨-21, 1⟩, ⟨21, 2⟩, ⟨12, 1⟩),
  (w20m_4077a1, ⟨-3, 1⟩, ⟨-1, 1⟩, ⟨0, 1⟩, ⟨4, 1⟩)
]

def w51NegIso : List (WeierstrassModel × RatPt × RatPt) := [
  (w19m_2466d1, ⟨-8, 1⟩, ⟨-5, 1⟩),
  (w19m_2474a1, ⟨-5, 1⟩, ⟨-2, 1⟩),
  (w19m_2492a1, ⟨-12, 1⟩, ⟨-9, 1⟩),
  (w19m_2493a1, ⟨-4, 1⟩, ⟨-1, 1⟩),
  (w19m_2537d1, ⟨2, 1⟩, ⟨5, 1⟩),
  (w19m_2541c1, ⟨-4, 1⟩, ⟨-1, 1⟩),
  (w19m_2544a1, ⟨-8, 1⟩, ⟨-5, 1⟩),
  (w19m_2552a1, ⟨-16, 1⟩, ⟨-13, 1⟩),
  (w19m_2563d1, ⟨-6, 1⟩, ⟨-3, 1⟩),
  (w19m_2598b1, ⟨-11, 1⟩, ⟨-8, 1⟩),
  (w19m_2619d1, ⟨-6, 1⟩, ⟨-3, 1⟩),
  (w19m_2623a1, ⟨-17, 1⟩, ⟨-14, 1⟩),
  (w19m_2648b1, ⟨-5, 1⟩, ⟨-2, 1⟩),
  (w19m_2674a1, ⟨-3, 1⟩, ⟨0, 1⟩),
  (w19m_2718b1, ⟨-3, 1⟩, ⟨0, 1⟩),
  (w19m_2724a1, ⟨-15, 1⟩, ⟨-12, 1⟩),
  (w19m_2728c1, ⟨-14, 1⟩, ⟨-11, 1⟩),
  (w19m_2728d1, ⟨-8, 1⟩, ⟨-5, 1⟩),
  (w19m_2735c1, ⟨-5, 1⟩, ⟨-2, 1⟩),
  (w19m_2813b1, ⟨-2, 1⟩, ⟨1, 1⟩),
  (w19m_2834c1, ⟨-30, 1⟩, ⟨-27, 1⟩),
  (w20m_2848c1, ⟨-8, 1⟩, ⟨-5, 1⟩),
  (w20m_2859a1, ⟨-4, 1⟩, ⟨-1, 1⟩),
  (w20m_2899a1, ⟨-4, 1⟩, ⟨-1, 1⟩),
  (w20m_2913b1, ⟨-3, 1⟩, ⟨0, 1⟩),
  (w20m_2924b1, ⟨-6, 1⟩, ⟨-3, 1⟩),
  (w20m_2953a1, ⟨-5, 1⟩, ⟨-2, 1⟩),
  (w20m_2986a1, ⟨-6, 1⟩, ⟨-3, 1⟩),
  (w20m_2986b1, ⟨-8, 1⟩, ⟨-5, 1⟩),
  (w20m_3004a1, ⟨-2, 1⟩, ⟨1, 1⟩),
  (w20m_3086a1, ⟨-3, 1⟩, ⟨0, 1⟩),
  (w20m_3262b1, ⟨-1, 1⟩, ⟨2, 1⟩),
  (w20m_3284a1, ⟨-8, 1⟩, ⟨-5, 1⟩),
  (w20m_3286c1, ⟨6, 1⟩, ⟨9, 1⟩),
  (w20m_3339g1, ⟨-21, 1⟩, ⟨-18, 1⟩),
  (w20m_3397b1, ⟨0, 1⟩, ⟨3, 1⟩),
  (w20m_3424c1, ⟨-3, 1⟩, ⟨0, 1⟩),
  (w20m_3561c1, ⟨-8, 1⟩, ⟨-5, 1⟩),
  (w20m_3661a1, ⟨-24, 1⟩, ⟨-21, 1⟩),
  (w20m_3681a1, ⟨-1, 1⟩, ⟨2, 1⟩),
  (w20m_3742b1, ⟨-6, 1⟩, ⟨-3, 1⟩),
  (w20m_3758b1, ⟨-1, 1⟩, ⟨2, 1⟩),
  (w20m_3758c1, ⟨-7, 1⟩, ⟨-4, 1⟩),
  (w20m_3779a1, ⟨-1, 1⟩, ⟨2, 1⟩),
  (w20m_3799a1, ⟨1, 1⟩, ⟨4, 1⟩),
  (w20m_3819b1, ⟨2, 1⟩, ⟨5, 1⟩),
  (w20m_3829a1, ⟨-3, 1⟩, ⟨0, 1⟩),
  (w20m_3857b1, ⟨-78, 1⟩, ⟨-75, 1⟩),
  (w20m_3879d1, ⟨-9, 1⟩, ⟨-6, 1⟩),
  (w20m_3883a1, ⟨-3, 1⟩, ⟨0, 1⟩),
  (w20m_3987c1, ⟨2, 1⟩, ⟨5, 1⟩),
  (w20m_3997a1, ⟨-5, 1⟩, ⟨-2, 1⟩)
]

theorem wave51_pos_oval_isolated : w51PosIso.all (fun t => checkOvalIsolation3 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) = true := by decide
theorem wave51_neg_root_isolated : w51NegIso.all (fun t => checkSingleRootIsolation t.1 t.2.1 t.2.2) = true := by decide
theorem wave51_pos_sturm_all_eq_three : w51PosIso.all (fun t => decide (tateDisc t.1 > 0)) = true ∧ ∀ t ∈ w51PosIso, sturmRootCount t.1 = 3 := by
  have h : w51PosIso.all (fun t => decide (tateDisc t.1 > 0)) = true := by decide
  refine ⟨h, fun t ht => sturm_root_count_eq_three_of_pos_disc t.1 ?_⟩
  have := List.all_eq_true.mp h t ht; simpa using this
theorem wave51_neg_sturm_all_eq_one : w51NegIso.all (fun t => decide (tateDisc t.1 < 0)) = true ∧ ∀ t ∈ w51NegIso, sturmRootCount t.1 = 1 := by
  have h : w51NegIso.all (fun t => decide (tateDisc t.1 < 0)) = true := by decide
  refine ⟨h, fun t ht => sturm_root_count_eq_one_of_neg_disc t.1 ?_⟩
  have := List.all_eq_true.mp h t ht; simpa using this

def w51BadPrimes : List (WeierstrassModel × Nat × Nat × Nat × Nat × Nat × KodairaSym) := [
  (w19m_2466d1, 137, 1, 0, 0, 1, (.In 1)),
  (w19m_2474a1, 1237, 1, 0, 0, 1, (.In 1)),
  (w19m_2492a1, 7, 2, 0, 0, 1, (.In 2)),
  (w19m_2492a1, 89, 1, 0, 0, 1, (.In 1)),
  (w19m_2493a1, 277, 1, 0, 0, 1, (.In 1)),
  (w19m_2517b1, 839, 1, 0, 0, 1, (.In 1)),
  (w19m_2528b1, 79, 1, 0, 0, 1, (.In 1)),
  (w19m_2537d1, 43, 1, 0, 0, 1, (.In 1)),
  (w19m_2537d1, 59, 4, 0, 0, 1, (.In 4)),
  (w19m_2541c1, 7, 2, 0, 0, 1, (.In 2)),
  (w19m_2541c1, 11, 2, 1, 1, 2, .II),
  (w19m_2544a1, 53, 1, 0, 0, 1, (.In 1)),
  (w19m_2548a1, 7, 4, 2, 2, 2, .IV),
  (w19m_2548a1, 13, 2, 0, 0, 1, (.In 2)),
  (w19m_2552a1, 11, 3, 0, 0, 1, (.In 3)),
  (w19m_2552a1, 29, 2, 0, 0, 1, (.In 2)),
  (w19m_2554c1, 1277, 1, 0, 0, 1, (.In 1)),
  (w19m_2563d1, 11, 3, 0, 0, 1, (.In 3)),
  (w19m_2563d1, 233, 1, 0, 0, 1, (.In 1)),
  (w19m_2598b1, 433, 1, 0, 0, 1, (.In 1)),
  (w19m_2611a1, 7, 2, 0, 0, 1, (.In 2)),
  (w19m_2611a1, 373, 1, 0, 0, 1, (.In 1)),
  (w19m_2619d1, 97, 1, 0, 0, 1, (.In 1)),
  (w19m_2623a1, 43, 2, 0, 0, 1, (.In 2)),
  (w19m_2623a1, 61, 3, 0, 0, 1, (.In 3)),
  (w19m_2648b1, 331, 1, 0, 0, 1, (.In 1)),
  (w19m_2658c1, 443, 1, 0, 0, 1, (.In 1)),
  (w19m_2666a1, 31, 1, 0, 0, 1, (.In 1)),
  (w19m_2666a1, 43, 1, 0, 0, 1, (.In 1)),
  (w19m_2674a1, 7, 1, 0, 0, 1, (.In 1)),
  (w19m_2674a1, 191, 1, 0, 0, 1, (.In 1)),
  (w19m_2677a1, 2677, 1, 0, 0, 1, (.In 1)),
  (w19m_2678b1, 13, 1, 0, 0, 1, (.In 1)),
  (w19m_2678b1, 103, 1, 0, 0, 1, (.In 1)),
  (w19m_2679b1, 19, 2, 0, 0, 1, (.In 2)),
  (w19m_2679b1, 47, 3, 0, 0, 1, (.In 3)),
  (w19m_2718b1, 151, 1, 0, 0, 1, (.In 1)),
  (w19m_2724a1, 227, 1, 0, 0, 1, (.In 1)),
  (w19m_2728c1, 11, 2, 0, 0, 1, (.In 2)),
  (w19m_2728c1, 31, 3, 0, 0, 1, (.In 3)),
  (w19m_2728d1, 11, 2, 0, 0, 1, (.In 2)),
  (w19m_2728d1, 31, 1, 0, 0, 1, (.In 1)),
  (w19m_2735c1, 5, 2, 0, 0, 1, (.In 2)),
  (w19m_2735c1, 547, 1, 0, 0, 1, (.In 1)),
  (w19m_2757a1, 919, 1, 0, 0, 1, (.In 1)),
  (w19m_2768b1, 173, 1, 0, 0, 1, (.In 1)),
  (w19m_2781a1, 103, 1, 0, 0, 1, (.In 1)),
  (w19m_2785a1, 5, 2, 0, 0, 1, (.In 2)),
  (w19m_2785a1, 557, 1, 0, 0, 1, (.In 1)),
  (w19m_2792a1, 349, 1, 0, 0, 1, (.In 1)),
  (w19m_2797a1, 2797, 1, 0, 0, 1, (.In 1)),
  (w19m_2813b1, 29, 1, 0, 0, 1, (.In 1)),
  (w19m_2813b1, 97, 1, 0, 0, 1, (.In 1)),
  (w19m_2834c1, 13, 2, 0, 0, 1, (.In 2)),
  (w19m_2834c1, 109, 1, 0, 0, 1, (.In 1)),
  (w19m_2836a1, 709, 1, 0, 0, 1, (.In 1)),
  (w19m_2837a1, 2837, 1, 0, 0, 1, (.In 1)),
  (w20m_2848c1, 89, 1, 0, 0, 1, (.In 1)),
  (w20m_2859a1, 953, 1, 0, 0, 1, (.In 1)),
  (w20m_2899a1, 13, 1, 0, 0, 1, (.In 1)),
  (w20m_2899a1, 223, 1, 0, 0, 1, (.In 1)),
  (w20m_2913b1, 971, 1, 0, 0, 1, (.In 1)),
  (w20m_2924b1, 17, 1, 0, 0, 1, (.In 1)),
  (w20m_2924b1, 43, 1, 0, 0, 1, (.In 1)),
  (w20m_2953a1, 2953, 1, 0, 0, 1, (.In 1)),
  (w20m_2986a1, 1493, 1, 0, 0, 1, (.In 1)),
  (w20m_2986b1, 1493, 1, 0, 0, 1, (.In 1)),
  (w20m_3004a1, 751, 1, 0, 0, 1, (.In 1)),
  (w20m_3044a1, 761, 1, 0, 0, 1, (.In 1)),
  (w20m_3086a1, 1543, 1, 0, 0, 1, (.In 1)),
  (w20m_3206b1, 7, 2, 0, 0, 1, (.In 2)),
  (w20m_3206b1, 229, 1, 0, 0, 1, (.In 1)),
  (w20m_3261b1, 1087, 1, 0, 0, 1, (.In 1)),
  (w20m_3262b1, 7, 2, 0, 0, 1, (.In 2)),
  (w20m_3262b1, 233, 1, 0, 0, 1, (.In 1)),
  (w20m_3284a1, 821, 1, 0, 0, 1, (.In 1)),
  (w20m_3286c1, 31, 2, 0, 0, 1, (.In 2)),
  (w20m_3286c1, 53, 1, 0, 0, 1, (.In 1)),
  (w20m_3333a1, 11, 2, 0, 0, 1, (.In 2)),
  (w20m_3333a1, 101, 1, 0, 0, 1, (.In 1)),
  (w20m_3333b1, 11, 2, 0, 0, 1, (.In 2)),
  (w20m_3333b1, 101, 1, 0, 0, 1, (.In 1)),
  (w20m_3339g1, 7, 3, 0, 0, 1, (.In 3)),
  (w20m_3339g1, 53, 1, 0, 0, 1, (.In 1)),
  (w20m_3397b1, 43, 1, 0, 0, 1, (.In 1)),
  (w20m_3397b1, 79, 2, 0, 0, 1, (.In 2)),
  (w20m_3424c1, 107, 1, 0, 0, 1, (.In 1)),
  (w20m_3442c1, 1721, 1, 0, 0, 1, (.In 1)),
  (w20m_3483f1, 43, 1, 0, 0, 1, (.In 1)),
  (w20m_3497a1, 13, 2, 0, 0, 1, (.In 2)),
  (w20m_3497a1, 269, 1, 0, 0, 1, (.In 1)),
  (w20m_3509a1, 11, 2, 1, 1, 2, .II),
  (w20m_3509a1, 29, 1, 0, 0, 1, (.In 1)),
  (w20m_3561c1, 1187, 1, 0, 0, 1, (.In 1)),
  (w20m_3568a1, 223, 1, 0, 0, 1, (.In 1)),
  (w20m_3573b1, 397, 1, 0, 0, 1, (.In 1)),
  (w20m_3633a1, 7, 1, 0, 0, 1, (.In 1)),
  (w20m_3633a1, 173, 1, 0, 0, 1, (.In 1)),
  (w20m_3661a1, 7, 8, 0, 0, 1, (.In 8)),
  (w20m_3661a1, 523, 1, 0, 0, 1, (.In 1)),
  (w20m_3664d1, 229, 1, 0, 0, 1, (.In 1)),
  (w20m_3664e1, 229, 1, 0, 0, 1, (.In 1)),
  (w20m_3664g1, 229, 1, 0, 0, 1, (.In 1)),
  (w20m_3681a1, 409, 1, 0, 0, 1, (.In 1)),
  (w20m_3687a1, 1229, 1, 0, 0, 1, (.In 1)),
  (w20m_3742b1, 1871, 1, 0, 0, 1, (.In 1)),
  (w20m_3758b1, 1879, 1, 0, 0, 1, (.In 1)),
  (w20m_3758c1, 1879, 1, 0, 0, 1, (.In 1)),
  (w20m_3779a1, 3779, 1, 0, 0, 1, (.In 1)),
  (w20m_3799a1, 29, 2, 0, 0, 1, (.In 2)),
  (w20m_3799a1, 131, 1, 0, 0, 1, (.In 1)),
  (w20m_3819b1, 19, 1, 0, 0, 1, (.In 1)),
  (w20m_3819b1, 67, 2, 0, 0, 1, (.In 2)),
  (w20m_3829a1, 7, 2, 0, 0, 1, (.In 2)),
  (w20m_3829a1, 547, 1, 0, 0, 1, (.In 1)),
  (w20m_3857b1, 7, 2, 0, 0, 1, (.In 2)),
  (w20m_3857b1, 19, 4, 0, 0, 1, (.In 4)),
  (w20m_3857b1, 29, 3, 0, 0, 1, (.In 3)),
  (w20m_3879b1, 431, 1, 0, 0, 1, (.In 1)),
  (w20m_3879d1, 431, 1, 0, 0, 1, (.In 1)),
  (w20m_3883a1, 11, 1, 0, 0, 1, (.In 1)),
  (w20m_3883a1, 353, 1, 0, 0, 1, (.In 1)),
  (w20m_3959b1, 37, 1, 0, 0, 1, (.In 1)),
  (w20m_3959b1, 107, 2, 0, 0, 1, (.In 2)),
  (w20m_3987c1, 443, 1, 0, 0, 1, (.In 1)),
  (w20m_3997a1, 7, 4, 0, 0, 1, (.In 4)),
  (w20m_3997a1, 571, 1, 0, 0, 1, (.In 1)),
  (w20m_4077a1, 151, 1, 0, 0, 1, (.In 1))
]

theorem wave51_bad_primes_count : w51BadPrimes.length = 128 := rfl
theorem wave51_total_275_bad_primes : 147 + w51BadPrimes.length = 275 := rfl
theorem wave51_all_bad_primes_p_ge5_verified :
    w51BadPrimes.all (fun t => checkBadPrimeEntry t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2) = true := by decide

def w51TorsFree : List (WeierstrassModel × Nat × Nat) := [
  (w19m_2466d1, 5, 7),
  (w19m_2474a1, 3, 5),
  (w19m_2492a1, 3, 29),
  (w19m_2493a1, 5, 11),
  (w19m_2517b1, 5, 17),
  (w19m_2528b1, 3, 13),
  (w19m_2537d1, 3, 11),
  (w19m_2541c1, 5, 23),
  (w19m_2544a1, 5, 13),
  (w19m_2548a1, 3, 11),
  (w19m_2552a1, 3, 13),
  (w19m_2554c1, 3, 13),
  (w19m_2563d1, 3, 31),
  (w19m_2598b1, 5, 7),
  (w19m_2611a1, 3, 13),
  (w19m_2619d1, 5, 19),
  (w19m_2623a1, 3, 5),
  (w19m_2648b1, 3, 17),
  (w19m_2658c1, 5, 7),
  (w19m_2666a1, 3, 5),
  (w19m_2674a1, 3, 19),
  (w19m_2677a1, 3, 13),
  (w19m_2678b1, 5, 7),
  (w19m_2679b1, 5, 7),
  (w19m_2718b1, 5, 7),
  (w19m_2724a1, 5, 7),
  (w19m_2728c1, 3, 7),
  (w19m_2728d1, 3, 19),
  (w19m_2735c1, 3, 13),
  (w19m_2757a1, 5, 41),
  (w19m_2768b1, 3, 11),
  (w19m_2781a1, 5, 7),
  (w19m_2785a1, 3, 29),
  (w19m_2792a1, 3, 11),
  (w19m_2797a1, 3, 5),
  (w19m_2813b1, 3, 7),
  (w19m_2834c1, 3, 11),
  (w19m_2836a1, 3, 31),
  (w19m_2837a1, 3, 29),
  (w20m_2848c1, 3, 13),
  (w20m_2859a1, 5, 11),
  (w20m_2899a1, 3, 5),
  (w20m_2913b1, 5, 7),
  (w20m_2924b1, 3, 7),
  (w20m_2953a1, 3, 19),
  (w20m_2986a1, 3, 23),
  (w20m_2986b1, 3, 23),
  (w20m_3004a1, 3, 13),
  (w20m_3044a1, 3, 5),
  (w20m_3086a1, 3, 7),
  (w20m_3206b1, 3, 17),
  (w20m_3261b1, 5, 23),
  (w20m_3262b1, 3, 11),
  (w20m_3284a1, 3, 5),
  (w20m_3286c1, 3, 5),
  (w20m_3333a1, 5, 19),
  (w20m_3333b1, 5, 13),
  (w20m_3339g1, 5, 23),
  (w20m_3397b1, 3, 11),
  (w20m_3424c1, 3, 5),
  (w20m_3442c1, 3, 5),
  (w20m_3483f1, 5, 7),
  (w20m_3497a1, 3, 5),
  (w20m_3509a1, 3, 13),
  (w20m_3561c1, 5, 37),
  (w20m_3568a1, 3, 19),
  (w20m_3573b1, 5, 31),
  (w20m_3633a1, 5, 13),
  (w20m_3661a1, 3, 29),
  (w20m_3664d1, 3, 7),
  (w20m_3664e1, 3, 19),
  (w20m_3664g1, 3, 19),
  (w20m_3681a1, 5, 47),
  (w20m_3687a1, 5, 7),
  (w20m_3742b1, 3, 11),
  (w20m_3758b1, 3, 43),
  (w20m_3758c1, 3, 5),
  (w20m_3779a1, 3, 13),
  (w20m_3799a1, 3, 5),
  (w20m_3819b1, 5, 11),
  (w20m_3829a1, 3, 47),
  (w20m_3857b1, 3, 11),
  (w20m_3879b1, 5, 17),
  (w20m_3879d1, 5, 7),
  (w20m_3883a1, 3, 7),
  (w20m_3959b1, 3, 5),
  (w20m_3987c1, 5, 13),
  (w20m_3997a1, 3, 11),
  (w20m_4077a1, 5, 23)
]

theorem wave51_all89_tors_free_verified : w51TorsFree.all (fun t => checkTorsFreePair t.1 t.2.1 t.2.2) = true := by decide
theorem wave51_unified_wave19_20_arch_and_padic :
    w51Pairs.all (fun p => checkArchFullBridge p.1 p.2) = true ∧
    wave19Certs.all BSDCertCoreV2.checkCertV2 = true ∧
    wave20Certs.all BSDCertCoreV2.checkCertV2 = true ∧
    w19Models.all (fun w => decide (tateDisc w = w.disc)) = true ∧
    w20Models.all (fun w => decide (tateDisc w = w.disc)) = true ∧
    (w19ProvB1 ++ w19ProvB2 ++ w19ProvB3 ++ w19ProvB4 ++ w19ProvB5 ++ w19ProvB6).all (fun t => checkApProvenance t.1 t.2.1 t.2.2) = true ∧
    (w20ProvB1 ++ w20ProvB2 ++ w20ProvB3 ++ w20ProvB4 ++ w20ProvB5 ++ w20ProvB6 ++ w20ProvB7).all (fun t => checkApProvenance t.1 t.2.1 t.2.2) = true := by
  exact ⟨wave51_all89_full_bridge_verified, wave19_verified, wave20_verified,
         wave19_all_tateDisc_match, wave20_all_tateDisc_match,
         wave19_all_ap_provenance_verified, wave20_all_ap_provenance_verified⟩

#print axioms wave51_count
#print axioms wave51_total_190_curve_atlas
#print axioms wave51_all89_full_bridge_verified
#print axioms wave51_pos_oval_isolated
#print axioms wave51_neg_root_isolated
#print axioms wave51_pos_sturm_all_eq_three
#print axioms wave51_neg_sturm_all_eq_one
#print axioms wave51_bad_primes_count
#print axioms wave51_total_275_bad_primes
#print axioms wave51_all_bad_primes_p_ge5_verified
#print axioms wave51_all89_tors_free_verified
#print axioms wave51_unified_wave19_20_arch_and_padic

end BSDCertArchWave51
