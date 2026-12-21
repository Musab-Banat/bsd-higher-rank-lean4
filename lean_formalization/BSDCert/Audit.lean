import BSDCert.Core
import BSDCert.Batch01
import BSDCert.Batch02
import BSDCert.Batch03
import BSDCert.Batch04
import BSDCert.Batch05
import BSDCert.Batch06
import BSDCert.Batch07
import BSDCert.Batch08
import BSDCert.Batch09
import BSDCert.Batch10
import BSDCert.Batch11
import BSDCert.Batch12
import BSDCert.Batch13
import BSDCert.Batch14
import BSDCert.Batch15
import BSDCert.Batch16
import BSDCert.Batch17
import BSDCert.Batch18
import BSDCert.Batch19

/-!
# BSD 5-Gate Certificate Aggregate Audit

Source CSV: `bsd_5gate_certs_v6.csv`
Total certificates: 308 across 19 parallel batch modules.

Composes batch-level `by decide` theorems using `all_append_true` and
`length_append_eq` so this module never re-reduces `checkCert` in the kernel.
-/

namespace BSDCert

/-- Complete list of all 308 certificates concatenated from parallel batches. -/
def allCerts : List FiveGateCert :=
  (batch01Certs ++ (batch02Certs ++ (batch03Certs ++ (batch04Certs ++ (batch05Certs ++ (batch06Certs ++ (batch07Certs ++ (batch08Certs ++ (batch09Certs ++ (batch10Certs ++ (batch11Certs ++ (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ batch19Certs))))))))))))))))))

/-- Exact total count theorem across all 19 batches. -/
theorem all_certs_count : allCerts.length = 308 :=
  length_append_eq batch01Certs (batch02Certs ++ (batch03Certs ++ (batch04Certs ++ (batch05Certs ++ (batch06Certs ++ (batch07Certs ++ (batch08Certs ++ (batch09Certs ++ (batch10Certs ++ (batch11Certs ++ (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ batch19Certs)))))))))))))))))
    batch01_count (length_append_eq batch02Certs (batch03Certs ++ (batch04Certs ++ (batch05Certs ++ (batch06Certs ++ (batch07Certs ++ (batch08Certs ++ (batch09Certs ++ (batch10Certs ++ (batch11Certs ++ (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ batch19Certs))))))))))))))))
    batch02_count (length_append_eq batch03Certs (batch04Certs ++ (batch05Certs ++ (batch06Certs ++ (batch07Certs ++ (batch08Certs ++ (batch09Certs ++ (batch10Certs ++ (batch11Certs ++ (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ batch19Certs)))))))))))))))
    batch03_count (length_append_eq batch04Certs (batch05Certs ++ (batch06Certs ++ (batch07Certs ++ (batch08Certs ++ (batch09Certs ++ (batch10Certs ++ (batch11Certs ++ (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ batch19Certs))))))))))))))
    batch04_count (length_append_eq batch05Certs (batch06Certs ++ (batch07Certs ++ (batch08Certs ++ (batch09Certs ++ (batch10Certs ++ (batch11Certs ++ (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ batch19Certs)))))))))))))
    batch05_count (length_append_eq batch06Certs (batch07Certs ++ (batch08Certs ++ (batch09Certs ++ (batch10Certs ++ (batch11Certs ++ (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ batch19Certs))))))))))))
    batch06_count (length_append_eq batch07Certs (batch08Certs ++ (batch09Certs ++ (batch10Certs ++ (batch11Certs ++ (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ batch19Certs)))))))))))
    batch07_count (length_append_eq batch08Certs (batch09Certs ++ (batch10Certs ++ (batch11Certs ++ (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ batch19Certs))))))))))
    batch08_count (length_append_eq batch09Certs (batch10Certs ++ (batch11Certs ++ (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ batch19Certs)))))))))
    batch09_count (length_append_eq batch10Certs (batch11Certs ++ (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ batch19Certs))))))))
    batch10_count (length_append_eq batch11Certs (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ batch19Certs)))))))
    batch11_count (length_append_eq batch12Certs (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ batch19Certs))))))
    batch12_count (length_append_eq batch13Certs (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ batch19Certs)))))
    batch13_count (length_append_eq batch14Certs (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ batch19Certs))))
    batch14_count (length_append_eq batch15Certs (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ batch19Certs)))
    batch15_count (length_append_eq batch16Certs (batch17Certs ++ (batch18Certs ++ batch19Certs))
    batch16_count (length_append_eq batch17Certs (batch18Certs ++ batch19Certs)
    batch17_count (length_append_eq batch18Certs batch19Certs
    batch18_count (batch19_count))))))))))))))))))

/-- Universal verification theorem across all 308 certificates (zero re-reduction). -/
theorem all_certs_verified : allCerts.all checkCert = true :=
  all_append_true checkCert batch01Certs (batch02Certs ++ (batch03Certs ++ (batch04Certs ++ (batch05Certs ++ (batch06Certs ++ (batch07Certs ++ (batch08Certs ++ (batch09Certs ++ (batch10Certs ++ (batch11Certs ++ (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ batch19Certs)))))))))))))))))
    batch01_verified (all_append_true checkCert batch02Certs (batch03Certs ++ (batch04Certs ++ (batch05Certs ++ (batch06Certs ++ (batch07Certs ++ (batch08Certs ++ (batch09Certs ++ (batch10Certs ++ (batch11Certs ++ (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ batch19Certs))))))))))))))))
    batch02_verified (all_append_true checkCert batch03Certs (batch04Certs ++ (batch05Certs ++ (batch06Certs ++ (batch07Certs ++ (batch08Certs ++ (batch09Certs ++ (batch10Certs ++ (batch11Certs ++ (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ batch19Certs)))))))))))))))
    batch03_verified (all_append_true checkCert batch04Certs (batch05Certs ++ (batch06Certs ++ (batch07Certs ++ (batch08Certs ++ (batch09Certs ++ (batch10Certs ++ (batch11Certs ++ (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ batch19Certs))))))))))))))
    batch04_verified (all_append_true checkCert batch05Certs (batch06Certs ++ (batch07Certs ++ (batch08Certs ++ (batch09Certs ++ (batch10Certs ++ (batch11Certs ++ (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ batch19Certs)))))))))))))
    batch05_verified (all_append_true checkCert batch06Certs (batch07Certs ++ (batch08Certs ++ (batch09Certs ++ (batch10Certs ++ (batch11Certs ++ (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ batch19Certs))))))))))))
    batch06_verified (all_append_true checkCert batch07Certs (batch08Certs ++ (batch09Certs ++ (batch10Certs ++ (batch11Certs ++ (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ batch19Certs)))))))))))
    batch07_verified (all_append_true checkCert batch08Certs (batch09Certs ++ (batch10Certs ++ (batch11Certs ++ (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ batch19Certs))))))))))
    batch08_verified (all_append_true checkCert batch09Certs (batch10Certs ++ (batch11Certs ++ (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ batch19Certs)))))))))
    batch09_verified (all_append_true checkCert batch10Certs (batch11Certs ++ (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ batch19Certs))))))))
    batch10_verified (all_append_true checkCert batch11Certs (batch12Certs ++ (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ batch19Certs)))))))
    batch11_verified (all_append_true checkCert batch12Certs (batch13Certs ++ (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ batch19Certs))))))
    batch12_verified (all_append_true checkCert batch13Certs (batch14Certs ++ (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ batch19Certs)))))
    batch13_verified (all_append_true checkCert batch14Certs (batch15Certs ++ (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ batch19Certs))))
    batch14_verified (all_append_true checkCert batch15Certs (batch16Certs ++ (batch17Certs ++ (batch18Certs ++ batch19Certs)))
    batch15_verified (all_append_true checkCert batch16Certs (batch17Certs ++ (batch18Certs ++ batch19Certs))
    batch16_verified (all_append_true checkCert batch17Certs (batch18Certs ++ batch19Certs)
    batch17_verified (all_append_true checkCert batch18Certs batch19Certs
    batch18_verified (batch19_verified))))))))))))))))))

end BSDCert

#print axioms BSDCert.batch01_count
#print axioms BSDCert.batch02_count
#print axioms BSDCert.batch03_count
#print axioms BSDCert.batch04_count
#print axioms BSDCert.batch05_count
#print axioms BSDCert.batch06_count
#print axioms BSDCert.batch07_count
#print axioms BSDCert.batch08_count
#print axioms BSDCert.batch09_count
#print axioms BSDCert.batch10_count
#print axioms BSDCert.batch11_count
#print axioms BSDCert.batch12_count
#print axioms BSDCert.batch13_count
#print axioms BSDCert.batch14_count
#print axioms BSDCert.batch15_count
#print axioms BSDCert.batch16_count
#print axioms BSDCert.batch17_count
#print axioms BSDCert.batch18_count
#print axioms BSDCert.batch19_count
#print axioms BSDCert.batch01_verified
#print axioms BSDCert.batch02_verified
#print axioms BSDCert.batch03_verified
#print axioms BSDCert.batch04_verified
#print axioms BSDCert.batch05_verified
#print axioms BSDCert.batch06_verified
#print axioms BSDCert.batch07_verified
#print axioms BSDCert.batch08_verified
#print axioms BSDCert.batch09_verified
#print axioms BSDCert.batch10_verified
#print axioms BSDCert.batch11_verified
#print axioms BSDCert.batch12_verified
#print axioms BSDCert.batch13_verified
#print axioms BSDCert.batch14_verified
#print axioms BSDCert.batch15_verified
#print axioms BSDCert.batch16_verified
#print axioms BSDCert.batch17_verified
#print axioms BSDCert.batch18_verified
#print axioms BSDCert.batch19_verified
#print axioms BSDCert.all_certs_count
#print axioms BSDCert.all_certs_verified
