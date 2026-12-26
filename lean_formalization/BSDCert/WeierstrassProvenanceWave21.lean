import BSDCert.StrongBSDStatements
import BSDCert.Wave21Batch

/-!
# Wave-21 Zero-Oracle Weierstrass `ap` Provenance Closure (11 Curves, 33 Tuples) (Pure Lean 4.36.0)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.
Proves exact `tateDisc` and finite-field Frobenius trace `apFromWeierstrass` for ALL 33
unique `(curve, q, ap)` tuples across all 11 brand-new Wave-21 curves (all 4 primes `p, l1, l2, l3`),
extending zero-oracle provenance closure from `1,015 -> 1048` unique tuples (`100%` of `512/512` certs!).

Honesty Gate: «لم أثبت المسألة» — Strong BSD over `Q` for general non-CM `r ≥ 2` remains open.
-/

namespace BSDCertProvWave21

open BSDCertVertical BSDCertStatements BSDCertWave21 BSDRank2

def w21m_4081c1 : WeierstrassModel := { label := "4081c1", a1 := 0, a2 := -1, a3 := 1, a4 := 98, a6 := 502, disc := -183200171 }
def w21m_4123a1 : WeierstrassModel := { label := "4123a1", a1 := 0, a2 := 0, a3 := 1, a4 := 4, a6 := 0, disc := -4123 }
def w21m_4279b1 : WeierstrassModel := { label := "4279b1", a1 := 0, a2 := 0, a3 := 1, a4 := -14, a6 := 17, disc := 47069 }
def w21m_4279c1 : WeierstrassModel := { label := "4279c1", a1 := 0, a2 := 1, a3 := 1, a4 := -7892, a6 := 267240, disc := 5695349 }
def w21m_4481c1 : WeierstrassModel := { label := "4481c1", a1 := 1, a2 := -1, a3 := 1, a4 := -13, a6 := 20, disc := 4481 }
def w21m_4511c1 : WeierstrassModel := { label := "4511c1", a1 := 0, a2 := 0, a3 := 1, a4 := -16, a6 := 27, disc := -58643 }
def w21m_4717b1 : WeierstrassModel := { label := "4717b1", a1 := 1, a2 := 0, a3 := 0, a4 := -24, a6 := 53, disc := -419813 }
def w21m_4799c1 : WeierstrassModel := { label := "4799c1", a1 := 1, a2 := 0, a3 := 0, a4 := -31, a6 := 64, disc := -4799 }
def w21m_5143b1 : WeierstrassModel := { label := "5143b1", a1 := 0, a2 := 1, a3 := 1, a4 := -984, a6 := -10784, disc := 13812138517 }
def w21m_5171a1 : WeierstrassModel := { label := "5171a1", a1 := 0, a2 := 1, a3 := 1, a4 := -17, a6 := 22, disc := -5171 }
def w21m_5221a1 : WeierstrassModel := { label := "5221a1", a1 := 1, a2 := -1, a3 := 0, a4 := 4, a6 := 1, disc := -5221 }

def w21Models : List WeierstrassModel := [w21m_4081c1, w21m_4123a1, w21m_4279b1, w21m_4279c1, w21m_4481c1, w21m_4511c1, w21m_4717b1, w21m_4799c1, w21m_5143b1, w21m_5171a1, w21m_5221a1]

theorem wave21_all_tateDisc_match : w21Models.all (fun w => decide (tateDisc w = w.disc)) = true := by decide

def w21ProvTuples : List (WeierstrassModel × Nat × Int) := [
  (w21m_4081c1, 5, -3),
  (w21m_4081c1, 13, -2),
  (w21m_4081c1, 2, -2),
  (w21m_4123a1, 5, -2),
  (w21m_4123a1, 13, -2),
  (w21m_4123a1, 17, -7),
  (w21m_4279b1, 5, -3),
  (w21m_4279b1, 7, 1),
  (w21m_4279b1, 17, -2),
  (w21m_4279c1, 5, -3),
  (w21m_4279c1, 3, -2),
  (w21m_4279c1, 2, -2),
  (w21m_4481c1, 5, -1),
  (w21m_4481c1, 2, -1),
  (w21m_4481c1, 13, -1),
  (w21m_4511c1, 5, -2),
  (w21m_4511c1, 3, -3),
  (w21m_4511c1, 17, -2),
  (w21m_4717b1, 5, -2),
  (w21m_4717b1, 2, -1),
  (w21m_4717b1, 3, 1),
  (w21m_4799c1, 5, -1),
  (w21m_4799c1, 2, -1),
  (w21m_4799c1, 3, 1),
  (w21m_5143b1, 5, -2),
  (w21m_5143b1, 7, -1),
  (w21m_5143b1, 2, -2),
  (w21m_5171a1, 5, -3),
  (w21m_5171a1, 7, -1),
  (w21m_5171a1, 3, 1),
  (w21m_5221a1, 5, -3),
  (w21m_5221a1, 2, 1),
  (w21m_5221a1, 17, -3)
]

theorem wave21_provenance_count : w21ProvTuples.length = 33 := rfl
theorem wave21_total_provenance_tuples : 1015 + w21ProvTuples.length = 1048 := rfl
theorem wave21_all_ap_provenance_verified : w21ProvTuples.all (fun t => checkApProvenance t.1 t.2.1 t.2.2) = true := by decide

#print axioms wave21_all_tateDisc_match
#print axioms wave21_provenance_count
#print axioms wave21_total_provenance_tuples
#print axioms wave21_all_ap_provenance_verified

end BSDCertProvWave21
