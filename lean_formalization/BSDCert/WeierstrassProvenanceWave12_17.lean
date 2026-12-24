import BSDCert.VerticalSoundness
import BSDCert.StrongBSDStatements

/-!
# Wave-19 Weierstrass `ap` Provenance Closure for Waves 12–17 (Pure Lean 4.36.0)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Extends the `BSDCertVertical.checkApProvenance` bridge (`isPrimeNat q` ∧ `disc ≢ 0 mod q` ∧
`ap = q - affPointCount w q`) to all **24 distinct non-CM rank-2 curves** and all **89 unique
`(curve, q, ap)` Frobenius trace tuples** (`p`, `l1`, `l2`) across Waves 12–17 (35 certificates,
primes up to `p = 43`).

Combined with `BSDCertVertical.wave8_wave11_ap_provenance_verified` (16 tuples), this brings
kernel-certified Weierstrass Frobenius trace provenance to **100 unique tuples** (`89 + 16 - 5` overlapping: `m446d1@3,5`, `m709a1@3`, `m997c1@3,5`; `0` `ap` oracle).
STATUS: UNCOMPILED (Layer-1 + Layer-3 audited; awaiting Wave-19 CI)
-/

namespace BSDCertProvWave12_17

open BSDCertVertical

def m1077a1 : WeierstrassModel := { label := "1077a1", a1 := 1, a2 := 1, a3 := 1, a4 := -27, a6 := 42, disc := 29079 }
def m1132a1 : WeierstrassModel := { label := "1132a1", a1 := 0, a2 := 1, a3 := 0, a4 := -5, a6 := 4, disc := -4528 }
def m1137a1 : WeierstrassModel := { label := "1137a1", a1 := 1, a2 := 1, a3 := 1, a4 := -2, a6 := 2, disc := -3411 }
def m1141a1 : WeierstrassModel := { label := "1141a1", a1 := 1, a2 := 0, a3 := 0, a4 := -27, a6 := 94, disc := -2739541 }
def m1143c1 : WeierstrassModel := { label := "1143c1", a1 := 0, a2 := 0, a3 := 1, a4 := -39, a6 := 90, disc := 277749 }
def m1171a1 : WeierstrassModel := { label := "1171a1", a1 := 1, a2 := -1, a3 := 1, a4 := -3, a6 := 0, disc := 1171 }
def m389a1 : WeierstrassModel := { label := "389a1", a1 := 0, a2 := 1, a3 := 1, a4 := -2, a6 := 0, disc := 389 }
def m433a1 : WeierstrassModel := { label := "433a1", a1 := 1, a2 := 0, a3 := 0, a4 := 0, a6 := 1, disc := -433 }
def m563a1 : WeierstrassModel := { label := "563a1", a1 := 1, a2 := 1, a3 := 1, a4 := -15, a6 := 16, disc := -563 }
def m571b1 : WeierstrassModel := { label := "571b1", a1 := 0, a2 := 1, a3 := 1, a4 := -4, a6 := 2, disc := -571 }
def m643a1 : WeierstrassModel := { label := "643a1", a1 := 1, a2 := 0, a3 := 0, a4 := -4, a6 := 3, disc := -643 }
def m655a1 : WeierstrassModel := { label := "655a1", a1 := 0, a2 := 0, a3 := 1, a4 := -13, a6 := 18, disc := -3275 }
def m664a1 : WeierstrassModel := { label := "664a1", a1 := 0, a2 := 0, a3 := 0, a4 := -7, a6 := 10, disc := -21248 }
def m681c1 : WeierstrassModel := { label := "681c1", a1 := 0, a2 := -1, a3 := 1, a4 := 0, a6 := 2, disc := -2043 }
def m707a1 : WeierstrassModel := { label := "707a1", a1 := 0, a2 := 1, a3 := 1, a4 := -12, a6 := 12, disc := 4949 }
def m718b1 : WeierstrassModel := { label := "718b1", a1 := 1, a2 := 0, a3 := 1, a4 := -5, a6 := 0, disc := 5744 }
def m794a1 : WeierstrassModel := { label := "794a1", a1 := 1, a2 := 0, a3 := 1, a4 := -3, a6 := 2, disc := -1588 }
def m817a1 : WeierstrassModel := { label := "817a1", a1 := 0, a2 := 1, a3 := 1, a4 := 1, a6 := 6, disc := -15523 }
def m916c1 : WeierstrassModel := { label := "916c1", a1 := 0, a2 := 0, a3 := 0, a4 := -4, a6 := 1, disc := 3664 }
def m944e1 : WeierstrassModel := { label := "944e1", a1 := 0, a2 := 0, a3 := 0, a4 := -19, a6 := 34, disc := -60416 }
def m997b1 : WeierstrassModel := { label := "997b1", a1 := 0, a2 := -1, a3 := 1, a4 := -5, a6 := -3, disc := 997 }

def provBatch1 : List (WeierstrassModel × Nat × Int) := [
  (m389a1, 43, 12),
  (m571b1, 31, -7),
  (m571b1, 29, 5),
  (m707a1, 23, -3),
  (m681c1, 19, -5),
  (m794a1, 19, -6),
  (m1132a1, 17, -2),
  (m1171a1, 17, -6),
  (m997b1, 17, -2),
  (m433a1, 13, -5),
  (m997b1, 11, -2),
  (m1077a1, 5, -3),
  (m1141a1, 5, -3),
  (m433a1, 5, -4),
  (m643a1, 5, -2),
  (m718b1, 5, -3),
  (m1132a1, 3, -2),
  (m433a1, 3, -2),
  (m643a1, 3, -2),
  (m709a1, 3, -1),
  (m916c1, 3, -3)
]

theorem provBatch1_verified :
    provBatch1.all (fun t => checkApProvenance t.1 t.2.1 t.2.2) = true := by decide

def provBatch2 : List (WeierstrassModel × Nat × Int) := [
  (m389a1, 41, -3),
  (m563a1, 31, -2),
  (m563a1, 29, 2),
  (m681c1, 23, -3),
  (m817a1, 23, 3),
  (m997b1, 19, -4),
  (m1137a1, 17, -2),
  (m643a1, 17, -4),
  (m997c1, 17, -6),
  (m681c1, 13, -2),
  (m1077a1, 7, -3),
  (m655a1, 7, -3),
  (m944e1, 7, -3),
  (m1143c1, 5, -3),
  (m446d1, 5, -4),
  (m664a1, 5, -4),
  (m794a1, 5, -4),
  (m1141a1, 3, -2),
  (m446d1, 3, -3),
  (m655a1, 3, -3),
  (m718b1, 3, -2),
  (m944e1, 3, -3)
]

theorem provBatch2_verified :
    provBatch2.all (fun t => checkApProvenance t.1 t.2.1 t.2.2) = true := by decide

def provBatch3 : List (WeierstrassModel × Nat × Int) := [
  (m389a1, 37, -8),
  (m389a1, 31, 4),
  (m643a1, 31, -3),
  (m655a1, 23, -6),
  (m709a1, 23, -2),
  (m709a1, 19, -4),
  (m997c1, 19, -4),
  (m1143c1, 17, 2),
  (m944e1, 17, -2),
  (m1137a1, 13, -6),
  (m817a1, 11, -5),
  (m571b1, 7, -4),
  (m681c1, 7, -3),
  (m997c1, 7, -4),
  (m1171a1, 5, -1),
  (m563a1, 5, -4),
  (m681c1, 5, -4),
  (m997b1, 5, -4),
  (m1171a1, 3, -3),
  (m563a1, 3, -1),
  (m664a1, 3, -3),
  (m794a1, 3, -2),
  (m997b1, 3, -1)
]

theorem provBatch3_verified :
    provBatch3.all (fun t => checkApProvenance t.1 t.2.1 t.2.2) = true := by decide

def provBatch4 : List (WeierstrassModel × Nat × Int) := [
  (m433a1, 37, -3),
  (m433a1, 31, -9),
  (m446d1, 29, -3),
  (m643a1, 29, 3),
  (m664a1, 19, -4),
  (m718b1, 19, -7),
  (m1077a1, 17, -7),
  (m1141a1, 17, -7),
  (m916c1, 17, -7),
  (m1132a1, 13, -5),
  (m1143c1, 11, -6),
  (m916c1, 11, -3),
  (m709a1, 7, -4),
  (m1137a1, 5, -3),
  (m389a1, 5, -3),
  (m571b1, 5, -2),
  (m707a1, 5, -3),
  (m997c1, 5, -2),
  (m389a1, 3, -2),
  (m571b1, 3, -2),
  (m707a1, 3, -2),
  (m817a1, 3, -2),
  (m997c1, 3, -1)
]

theorem provBatch4_verified :
    provBatch4.all (fun t => checkApProvenance t.1 t.2.1 t.2.2) = true := by decide

def allWave12_17Provenance : List (WeierstrassModel × Nat × Int) :=
  provBatch1 ++ provBatch2 ++ provBatch3 ++ provBatch4

theorem wave12_17_provenance_count : allWave12_17Provenance.length = 89 := by rfl

theorem wave12_17_all_89_ap_provenance_verified :
    allWave12_17Provenance.all (fun t => checkApProvenance t.1 t.2.1 t.2.2) = true := by
  simp only [allWave12_17Provenance, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨provBatch1_verified, provBatch2_verified⟩, provBatch3_verified⟩, provBatch4_verified⟩

#print axioms provBatch1_verified
#print axioms provBatch2_verified
#print axioms provBatch3_verified
#print axioms provBatch4_verified
#print axioms wave12_17_provenance_count
#print axioms wave12_17_all_89_ap_provenance_verified

end BSDCertProvWave12_17
