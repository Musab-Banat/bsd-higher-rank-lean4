import BSDCert.Core
import BSDCert.CoreV2
import BSDCert.Audit

/-!
# Strict CoreV2 Guard Upgrade Across All 323 Legacy Certificates (+ 4 TamPole = 327)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.
Upgrades all 323 legacy certificates in `BSDCert.Batch01..20` to satisfy the three strict
`BSDCertCoreV2` guards (odd-step `isPrimeNat`, Hasse bounds `ap² ≤ 4p` / `al_i² ≤ 4l_i`,
and coprimality `N % p ≠ 0`, `N % l_i ≠ 0`, `l_i ≠ p`) without duplicating certificate data.
STATUS: UNCOMPILED (Layer-1 static-audited; awaiting CI #74)
-/

namespace BSDCertStrictV2

open BSDCert
open BSDCertCoreV2

/-- The three strict `CoreV2` guards not checked by legacy `BSDCert.checkCert`. -/
def checkExtraV2 (c : FiveGateCert) : Bool :=
  let p := c.p
  let g0_prime :=
    p ≥ 5 &&
    isPrimeNat p &&
    isPrimeNat c.l1 &&
    isPrimeNat c.l2 &&
    isPrimeNat c.l3
  let g0_hasse :=
    c.ap * c.ap ≤ 4 * Int.ofNat p &&
    c.al1 * c.al1 ≤ 4 * Int.ofNat c.l1 &&
    c.al2 * c.al2 ≤ 4 * Int.ofNat c.l2 &&
    c.al3 * c.al3 ≤ 4 * Int.ofNat c.l3
  let g0_coprime :=
    c.N % p != 0 &&
    c.N % c.l1 != 0 && c.l1 != p &&
    c.N % c.l2 != 0 && c.l2 != p &&
    c.N % c.l3 != 0 && c.l3 != p
  g0_prime && g0_hasse && g0_coprime

theorem batch01_extra_v2 : batch01Certs.all checkExtraV2 = true := by decide
theorem batch02_extra_v2 : batch02Certs.all checkExtraV2 = true := by decide
theorem batch03_extra_v2 : batch03Certs.all checkExtraV2 = true := by decide
theorem batch04_extra_v2 : batch04Certs.all checkExtraV2 = true := by decide
theorem batch05_extra_v2 : batch05Certs.all checkExtraV2 = true := by decide
theorem batch06_extra_v2 : batch06Certs.all checkExtraV2 = true := by decide
theorem batch07_extra_v2 : batch07Certs.all checkExtraV2 = true := by decide
theorem batch08_extra_v2 : batch08Certs.all checkExtraV2 = true := by decide
theorem batch09_extra_v2 : batch09Certs.all checkExtraV2 = true := by decide
theorem batch10_extra_v2 : batch10Certs.all checkExtraV2 = true := by decide
theorem batch11_extra_v2 : batch11Certs.all checkExtraV2 = true := by decide
theorem batch12_extra_v2 : batch12Certs.all checkExtraV2 = true := by decide
theorem batch13_extra_v2 : batch13Certs.all checkExtraV2 = true := by decide
theorem batch14_extra_v2 : batch14Certs.all checkExtraV2 = true := by decide
theorem batch15_extra_v2 : batch15Certs.all checkExtraV2 = true := by decide
theorem batch16_extra_v2 : batch16Certs.all checkExtraV2 = true := by decide
theorem batch17_extra_v2 : batch17Certs.all checkExtraV2 = true := by decide
theorem batch18_extra_v2 : batch18Certs.all checkExtraV2 = true := by decide
theorem batch19_extra_v2 : batch19Certs.all checkExtraV2 = true := by decide
theorem batch20_extra_v2 : batch20Certs.all checkExtraV2 = true := by decide

/-- All 323 legacy certificates satisfy strict `CoreV2` primality, Hasse, and coprimality guards (O(1) composition). -/
theorem all_323_extra_v2_verified : allCerts.all checkExtraV2 = true :=
  (all_append_true checkExtraV2 batch01Certs (batch02Certs ++ (batch03Certs ++ (batch04Certs ++ (batch05Certs ++ (batch06Certs ++ (batch07Certs ++ (batch08Certs ++ (batch09Certs ++ (batch10Certs ++ (batch11Certs ++ (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ (batch19Certs ++ batch20Certs)))))))))))))))))) batch01_extra_v2 (all_append_true checkExtraV2 batch02Certs (batch03Certs ++ (batch04Certs ++ (batch05Certs ++ (batch06Certs ++ (batch07Certs ++ (batch08Certs ++ (batch09Certs ++ (batch10Certs ++ (batch11Certs ++ (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ (batch19Certs ++ batch20Certs))))))))))))))))) batch02_extra_v2 (all_append_true checkExtraV2 batch03Certs (batch04Certs ++ (batch05Certs ++ (batch06Certs ++ (batch07Certs ++ (batch08Certs ++ (batch09Certs ++ (batch10Certs ++ (batch11Certs ++ (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ (batch19Certs ++ batch20Certs)))))))))))))))) batch03_extra_v2 (all_append_true checkExtraV2 batch04Certs (batch05Certs ++ (batch06Certs ++ (batch07Certs ++ (batch08Certs ++ (batch09Certs ++ (batch10Certs ++ (batch11Certs ++ (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ (batch19Certs ++ batch20Certs))))))))))))))) batch04_extra_v2 (all_append_true checkExtraV2 batch05Certs (batch06Certs ++ (batch07Certs ++ (batch08Certs ++ (batch09Certs ++ (batch10Certs ++ (batch11Certs ++ (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ (batch19Certs ++ batch20Certs)))))))))))))) batch05_extra_v2 (all_append_true checkExtraV2 batch06Certs (batch07Certs ++ (batch08Certs ++ (batch09Certs ++ (batch10Certs ++ (batch11Certs ++ (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ (batch19Certs ++ batch20Certs))))))))))))) batch06_extra_v2 (all_append_true checkExtraV2 batch07Certs (batch08Certs ++ (batch09Certs ++ (batch10Certs ++ (batch11Certs ++ (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ (batch19Certs ++ batch20Certs)))))))))))) batch07_extra_v2 (all_append_true checkExtraV2 batch08Certs (batch09Certs ++ (batch10Certs ++ (batch11Certs ++ (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ (batch19Certs ++ batch20Certs))))))))))) batch08_extra_v2 (all_append_true checkExtraV2 batch09Certs (batch10Certs ++ (batch11Certs ++ (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ (batch19Certs ++ batch20Certs)))))))))) batch09_extra_v2 (all_append_true checkExtraV2 batch10Certs (batch11Certs ++ (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ (batch19Certs ++ batch20Certs))))))))) batch10_extra_v2 (all_append_true checkExtraV2 batch11Certs (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ (batch19Certs ++ batch20Certs)))))))) batch11_extra_v2 (all_append_true checkExtraV2 batch12Certs (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ (batch19Certs ++ batch20Certs))))))) batch12_extra_v2 (all_append_true checkExtraV2 batch13Certs (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ (batch19Certs ++ batch20Certs)))))) batch13_extra_v2 (all_append_true checkExtraV2 batch14Certs (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ (batch19Certs ++ batch20Certs))))) batch14_extra_v2 (all_append_true checkExtraV2 batch15Certs (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ (batch19Certs ++ batch20Certs)))) batch15_extra_v2 (all_append_true checkExtraV2 batch16Certs (batch17Certs ++ (batch18Certs ++ (batch19Certs ++ batch20Certs))) batch16_extra_v2 (all_append_true checkExtraV2 batch17Certs (batch18Certs ++ (batch19Certs ++ batch20Certs)) batch17_extra_v2 (all_append_true checkExtraV2 batch18Certs (batch19Certs ++ batch20Certs) batch18_extra_v2 (all_append_true checkExtraV2 batch19Certs batch20Certs batch19_extra_v2 batch20_extra_v2)))))))))))))))))))

/-- Combined strict verification: every legacy certificate satisfies both `checkExtraV2` and `checkCert`. -/
theorem all_323_strict_verified : allCerts.all (fun c => checkExtraV2 c && checkCert c) = true := by
  rw [List.all_eq_true]
  intro c hc
  have h1 : checkExtraV2 c = true := (List.all_eq_true.mp all_323_extra_v2_verified) c hc
  have h2 : checkCert c = true := (List.all_eq_true.mp all_certs_verified) c hc
  simp [h1, h2]

/-- Unified total count of strictly guarded certificates: 323 legacy + 4 Wave-8 TamPole = 327. -/
theorem total_327_strict_certs_count : allCerts.length + wave8TamPoleCerts.length = 327 := by
  rw [all_certs_count, wave8_tampole_count]

#print axioms batch01_extra_v2
#print axioms batch02_extra_v2
#print axioms batch03_extra_v2
#print axioms batch04_extra_v2
#print axioms batch05_extra_v2
#print axioms batch06_extra_v2
#print axioms batch07_extra_v2
#print axioms batch08_extra_v2
#print axioms batch09_extra_v2
#print axioms batch10_extra_v2
#print axioms batch11_extra_v2
#print axioms batch12_extra_v2
#print axioms batch13_extra_v2
#print axioms batch14_extra_v2
#print axioms batch15_extra_v2
#print axioms batch16_extra_v2
#print axioms batch17_extra_v2
#print axioms batch18_extra_v2
#print axioms batch19_extra_v2
#print axioms batch20_extra_v2
#print axioms all_323_extra_v2_verified
#print axioms all_323_strict_verified
#print axioms total_327_strict_certs_count

end BSDCertStrictV2
