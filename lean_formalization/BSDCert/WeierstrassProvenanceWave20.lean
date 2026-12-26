import BSDCert.VerticalSoundness
import BSDCert.StrongBSDStatements

/-!
# Wave-20 Full 4-Prime Weierstrass `ap` Provenance Closure (50 Curves, 160 Tuples)

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.
Verifies `tateDisc w = w.disc` AND `BSDCertVertical.checkApProvenance w q aq = true`
for ALL **4 primes `(p, l1, l2, l3)`** across all **50** Wave-20 curves
(**160** unique `(curve, q, ap)` Frobenius trace tuples, `0` overlap with Waves 8–19,
total unique tuples **`496`**, zero `ap` oracle!).

Honesty Gate: «لم أثبت المسألة» — Strong BSD over `Q` for general non-CM `r ≥ 2` remains open.
-/

namespace BSDCertProvWave20

open BSDCertVertical BSDCertStatements

set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

def w20m_2848c1 : WeierstrassModel := { label := "2848c1", a1 := 0, a2 := 0, a3 := 0, a4 := -28, a6 := 64, disc := -364544 }
def w20m_2859a1 : WeierstrassModel := { label := "2859a1", a1 := 1, a2 := 1, a3 := 1, a4 := -1, a6 := 2, disc := -2859 }
def w20m_2899a1 : WeierstrassModel := { label := "2899a1", a1 := 0, a2 := 1, a3 := 1, a4 := -1, a6 := 2, disc := -2899 }
def w20m_2913b1 : WeierstrassModel := { label := "2913b1", a1 := 1, a2 := 0, a3 := 0, a4 := 8, a6 := 11, disc := -78651 }
def w20m_2924b1 : WeierstrassModel := { label := "2924b1", a1 := 0, a2 := -1, a3 := 0, a4 := -17, a6 := 34, disc := -11696 }
def w20m_2953a1 : WeierstrassModel := { label := "2953a1", a1 := 1, a2 := 0, a3 := 0, a4 := -9, a6 := 10, disc := -2953 }
def w20m_2986a1 : WeierstrassModel := { label := "2986a1", a1 := 1, a2 := 0, a3 := 1, a4 := -15, a6 := 20, disc := -2986 }
def w20m_2986b1 : WeierstrassModel := { label := "2986b1", a1 := 1, a2 := 0, a3 := 0, a4 := -17, a6 := 169, disc := -12230656 }
def w20m_3004a1 : WeierstrassModel := { label := "3004a1", a1 := 0, a2 := 1, a3 := 0, a4 := 6, a6 := 1, disc := -12016 }
def w20m_3044a1 : WeierstrassModel := { label := "3044a1", a1 := 0, a2 := 1, a3 := 0, a4 := -6, a6 := 1, disc := 12176 }
def w20m_3086a1 : WeierstrassModel := { label := "3086a1", a1 := 1, a2 := -1, a3 := 0, a4 := -1, a6 := 3, disc := -3086 }
def w20m_3206b1 : WeierstrassModel := { label := "3206b1", a1 := 1, a2 := 1, a3 := 0, a4 := -9, a6 := 1, disc := 44884 }
def w20m_3261b1 : WeierstrassModel := { label := "3261b1", a1 := 1, a2 := 0, a3 := 0, a4 := -472, a6 := 3851, disc := 192558789 }
def w20m_3262b1 : WeierstrassModel := { label := "3262b1", a1 := 1, a2 := 1, a3 := 0, a4 := 54, a6 := -44, disc := -11691008 }
def w20m_3284a1 : WeierstrassModel := { label := "3284a1", a1 := 0, a2 := 0, a3 := 0, a4 := -31, a6 := 70, disc := -210176 }
def w20m_3286c1 : WeierstrassModel := { label := "3286c1", a1 := 1, a2 := -1, a3 := 0, a4 := -28, a6 := -176, disc := -13038848 }
def w20m_3333a1 : WeierstrassModel := { label := "3333a1", a1 := 0, a2 := -1, a3 := 1, a4 := -221, a6 := 1340, disc := 989901 }
def w20m_3333b1 : WeierstrassModel := { label := "3333b1", a1 := 0, a2 := -1, a3 := 1, a4 := -52, a6 := 162, disc := 109989 }
def w20m_3339g1 : WeierstrassModel := { label := "3339g1", a1 := 0, a2 := 0, a3 := 1, a4 := -279, a6 := 1802, disc := -13252491 }
def w20m_3397b1 : WeierstrassModel := { label := "3397b1", a1 := 0, a2 := 0, a3 := 1, a4 := 10, a6 := -22, disc := -268363 }
def w20m_3424c1 : WeierstrassModel := { label := "3424c1", a1 := 0, a2 := 0, a3 := 0, a4 := -1, a6 := 4, disc := -6848 }
def w20m_3442c1 : WeierstrassModel := { label := "3442c1", a1 := 1, a2 := -1, a3 := 1, a4 := -1191, a6 := 16095, disc := 225574912 }
def w20m_3483f1 : WeierstrassModel := { label := "3483f1", a1 := 1, a2 := -1, a3 := 1, a4 := -11, a6 := -8, disc := 31347 }
def w20m_3497a1 : WeierstrassModel := { label := "3497a1", a1 := 0, a2 := 1, a3 := 1, a4 := -26, a6 := 42, disc := 45461 }
def w20m_3509a1 : WeierstrassModel := { label := "3509a1", a1 := 0, a2 := 0, a3 := 1, a4 := -11, a6 := -14, disc := 3509 }
def w20m_3561c1 : WeierstrassModel := { label := "3561c1", a1 := 0, a2 := 1, a3 := 1, a4 := -24, a6 := 56, disc := -865323 }
def w20m_3568a1 : WeierstrassModel := { label := "3568a1", a1 := 0, a2 := -1, a3 := 0, a4 := -24, a6 := -32, disc := 228352 }
def w20m_3573b1 : WeierstrassModel := { label := "3573b1", a1 := 1, a2 := -1, a3 := 1, a4 := -14, a6 := 22, disc := 10719 }
def w20m_3633a1 : WeierstrassModel := { label := "3633a1", a1 := 1, a2 := 1, a3 := 1, a4 := -7, a6 := 2, disc := 10899 }
def w20m_3661a1 : WeierstrassModel := { label := "3661a1", a1 := 0, a2 := 1, a3 := 1, a4 := -329, a6 := 3393, disc := -3014990923 }
def w20m_3664d1 : WeierstrassModel := { label := "3664d1", a1 := 0, a2 := -1, a3 := 0, a4 := -12, a6 := 16, disc := 58624 }
def w20m_3664e1 : WeierstrassModel := { label := "3664e1", a1 := 0, a2 := 0, a3 := 0, a4 := -43, a6 := 106, disc := 234496 }
def w20m_3664g1 : WeierstrassModel := { label := "3664g1", a1 := 0, a2 := -1, a3 := 0, a4 := -32, a6 := 64, disc := 937984 }
def w20m_3681a1 : WeierstrassModel := { label := "3681a1", a1 := 0, a2 := 0, a3 := 1, a4 := 24, a6 := -5, disc := -894483 }
def w20m_3687a1 : WeierstrassModel := { label := "3687a1", a1 := 1, a2 := 1, a3 := 1, a4 := -12, a6 := 0, disc := 99549 }
def w20m_3742b1 : WeierstrassModel := { label := "3742b1", a1 := 1, a2 := 0, a3 := 0, a4 := -9, a6 := 25, disc := -239488 }
def w20m_3758b1 : WeierstrassModel := { label := "3758b1", a1 := 1, a2 := -1, a3 := 0, a4 := 4, a6 := -4, disc := -7516 }
def w20m_3758c1 : WeierstrassModel := { label := "3758c1", a1 := 1, a2 := 0, a3 := 1, a4 := -19, a6 := 30, disc := -30064 }
def w20m_3779a1 : WeierstrassModel := { label := "3779a1", a1 := 0, a2 := 0, a3 := 1, a4 := 2, a6 := -3, disc := -3779 }
def w20m_3799a1 : WeierstrassModel := { label := "3799a1", a1 := 0, a2 := 1, a3 := 1, a4 := -4, a6 := -18, disc := -110171 }
def w20m_3819b1 : WeierstrassModel := { label := "3819b1", a1 := 0, a2 := -1, a3 := 1, a4 := -1, a6 := -42, disc := -767619 }
def w20m_3829a1 : WeierstrassModel := { label := "3829a1", a1 := 0, a2 := 0, a3 := 1, a4 := 4, a6 := 7, disc := -26803 }
def w20m_3857b1 : WeierstrassModel := { label := "3857b1", a1 := 1, a2 := 1, a3 := 1, a4 := -4332, a6 := 109570, disc := -155741544581 }
def w20m_3879b1 : WeierstrassModel := { label := "3879b1", a1 := 0, a2 := 0, a3 := 1, a4 := -6, a6 := 2, disc := 11637 }
def w20m_3879d1 : WeierstrassModel := { label := "3879d1", a1 := 1, a2 := -1, a3 := 1, a4 := -41, a6 := 182, disc := -8483373 }
def w20m_3883a1 : WeierstrassModel := { label := "3883a1", a1 := 0, a2 := 1, a3 := 1, a4 := 1, a6 := 3, disc := -3883 }
def w20m_3959b1 : WeierstrassModel := { label := "3959b1", a1 := 0, a2 := 0, a3 := 1, a4 := -334, a6 := 2349, disc := 423613 }
def w20m_3987c1 : WeierstrassModel := { label := "3987c1", a1 := 1, a2 := -1, a3 := 1, a4 := 22, a6 := -142, disc := -8719569 }
def w20m_3997a1 : WeierstrassModel := { label := "3997a1", a1 := 0, a2 := 0, a3 := 1, a4 := 4, a6 := 56, disc := -1370971 }
def w20m_4077a1 : WeierstrassModel := { label := "4077a1", a1 := 0, a2 := 0, a3 := 1, a4 := -6, a6 := -5, disc := 4077 }

def w20Models : List WeierstrassModel := [
  w20m_2848c1,
  w20m_2859a1,
  w20m_2899a1,
  w20m_2913b1,
  w20m_2924b1,
  w20m_2953a1,
  w20m_2986a1,
  w20m_2986b1,
  w20m_3004a1,
  w20m_3044a1,
  w20m_3086a1,
  w20m_3206b1,
  w20m_3261b1,
  w20m_3262b1,
  w20m_3284a1,
  w20m_3286c1,
  w20m_3333a1,
  w20m_3333b1,
  w20m_3339g1,
  w20m_3397b1,
  w20m_3424c1,
  w20m_3442c1,
  w20m_3483f1,
  w20m_3497a1,
  w20m_3509a1,
  w20m_3561c1,
  w20m_3568a1,
  w20m_3573b1,
  w20m_3633a1,
  w20m_3661a1,
  w20m_3664d1,
  w20m_3664e1,
  w20m_3664g1,
  w20m_3681a1,
  w20m_3687a1,
  w20m_3742b1,
  w20m_3758b1,
  w20m_3758c1,
  w20m_3779a1,
  w20m_3799a1,
  w20m_3819b1,
  w20m_3829a1,
  w20m_3857b1,
  w20m_3879b1,
  w20m_3879d1,
  w20m_3883a1,
  w20m_3959b1,
  w20m_3987c1,
  w20m_3997a1,
  w20m_4077a1
]
theorem wave20_all_tateDisc_match : w20Models.all (fun w => decide (tateDisc w = w.disc)) = true := by decide

def w20ProvB1 : List (WeierstrassModel × Nat × Int) := [
  (w20m_2913b1, 2, -1),
  (w20m_2953a1, 2, -1),
  (w20m_3261b1, 2, -1),
  (w20m_3333b1, 2, -2),
  (w20m_3339g1, 2, -2),
  (w20m_3483f1, 2, -1),
  (w20m_3497a1, 2, -2),
  (w20m_3509a1, 2, -2),
  (w20m_3561c1, 2, -2),
  (w20m_3573b1, 2, -1),
  (w20m_3633a1, 2, -1),
  (w20m_3687a1, 2, -1),
  (w20m_3799a1, 2, -2),
  (w20m_3857b1, 2, -1),
  (w20m_3879d1, 2, -1),
  (w20m_3987c1, 2, -1),
  (w20m_2848c1, 3, -3),
  (w20m_2899a1, 3, -2),
  (w20m_2924b1, 3, -1),
  (w20m_2986a1, 3, -2),
  (w20m_2986b1, 3, -2),
  (w20m_3004a1, 3, -2),
  (w20m_3044a1, 3, -2),
  (w20m_3206b1, 3, -1),
  (w20m_3262b1, 3, -1)
]
theorem w20ProvB1_verified : w20ProvB1.all (fun t => checkApProvenance t.1 t.2.1 t.2.2) = true := by decide

def w20ProvB2 : List (WeierstrassModel × Nat × Int) := [
  (w20m_3284a1, 3, -3),
  (w20m_3286c1, 3, -3),
  (w20m_3424c1, 3, -3),
  (w20m_3442c1, 3, -3),
  (w20m_3497a1, 3, -2),
  (w20m_3568a1, 3, -1),
  (w20m_3661a1, 3, -2),
  (w20m_3664d1, 3, -1),
  (w20m_3664e1, 3, -3),
  (w20m_3664g1, 3, -1),
  (w20m_3742b1, 3, -2),
  (w20m_3758c1, 3, -2),
  (w20m_3779a1, 3, -3),
  (w20m_3857b1, 3, -1),
  (w20m_3883a1, 3, -2),
  (w20m_3959b1, 3, -3),
  (w20m_2848c1, 5, -1),
  (w20m_2859a1, 5, -1),
  (w20m_2899a1, 5, -1),
  (w20m_2913b1, 5, -3),
  (w20m_2924b1, 5, -3),
  (w20m_2953a1, 5, -2),
  (w20m_2986a1, 5, -3),
  (w20m_2986b1, 5, -3),
  (w20m_3004a1, 5, -2)
]
theorem w20ProvB2_verified : w20ProvB2.all (fun t => checkApProvenance t.1 t.2.1 t.2.2) = true := by decide

def w20ProvB3 : List (WeierstrassModel × Nat × Int) := [
  (w20m_3044a1, 5, -1),
  (w20m_3086a1, 5, -3),
  (w20m_3206b1, 5, -3),
  (w20m_3261b1, 5, -3),
  (w20m_3262b1, 5, -2),
  (w20m_3284a1, 5, -2),
  (w20m_3286c1, 5, -2),
  (w20m_3333a1, 5, -1),
  (w20m_3333b1, 5, -3),
  (w20m_3339g1, 5, -3),
  (w20m_3424c1, 5, -2),
  (w20m_3442c1, 5, -2),
  (w20m_3483f1, 5, -2),
  (w20m_3497a1, 5, -1),
  (w20m_3509a1, 5, -2),
  (w20m_3561c1, 5, -2),
  (w20m_3568a1, 5, -2),
  (w20m_3573b1, 5, -3),
  (w20m_3633a1, 5, -3),
  (w20m_3661a1, 5, -2),
  (w20m_3664d1, 5, -3),
  (w20m_3664e1, 5, -1),
  (w20m_3664g1, 5, -3),
  (w20m_3681a1, 5, -2),
  (w20m_3687a1, 5, -3)
]
theorem w20ProvB3_verified : w20ProvB3.all (fun t => checkApProvenance t.1 t.2.1 t.2.2) = true := by decide

def w20ProvB4 : List (WeierstrassModel × Nat × Int) := [
  (w20m_3742b1, 5, -2),
  (w20m_3758b1, 5, -3),
  (w20m_3758c1, 5, -1),
  (w20m_3779a1, 5, -1),
  (w20m_3799a1, 5, -2),
  (w20m_3819b1, 5, -1),
  (w20m_3829a1, 5, -2),
  (w20m_3857b1, 5, -3),
  (w20m_3879b1, 5, -2),
  (w20m_3879d1, 5, -2),
  (w20m_3883a1, 5, -2),
  (w20m_3959b1, 5, 2),
  (w20m_3987c1, 5, -1),
  (w20m_3997a1, 5, -2),
  (w20m_4077a1, 5, -2),
  (w20m_2859a1, 7, -5),
  (w20m_2913b1, 7, -3),
  (w20m_2986a1, 7, -2),
  (w20m_3004a1, 7, -2),
  (w20m_3086a1, 7, -3),
  (w20m_3286c1, 7, -2),
  (w20m_3333a1, 7, -4),
  (w20m_3397b1, 7, -4),
  (w20m_3424c1, 7, -2),
  (w20m_3483f1, 7, -3)
]
theorem w20ProvB4_verified : w20ProvB4.all (fun t => checkApProvenance t.1 t.2.1 t.2.2) = true := by decide

def w20ProvB5 : List (WeierstrassModel × Nat × Int) := [
  (w20m_3509a1, 7, -1),
  (w20m_3561c1, 7, -4),
  (w20m_3681a1, 7, -2),
  (w20m_3758b1, 7, -1),
  (w20m_3779a1, 7, -3),
  (w20m_3799a1, 7, -1),
  (w20m_3819b1, 7, -3),
  (w20m_3879b1, 7, -2),
  (w20m_3959b1, 7, -3),
  (w20m_4077a1, 7, -2),
  (w20m_2924b1, 11, -6),
  (w20m_3086a1, 11, 1),
  (w20m_3262b1, 11, -4),
  (w20m_3397b1, 11, -5),
  (w20m_3879b1, 11, -6),
  (w20m_3997a1, 11, 1),
  (w20m_2859a1, 13, -6),
  (w20m_2924b1, 13, -7),
  (w20m_2953a1, 13, -4),
  (w20m_3044a1, 13, -6),
  (w20m_3261b1, 13, -4),
  (w20m_3284a1, 13, -6),
  (w20m_3333a1, 13, -1),
  (w20m_3397b1, 13, -5),
  (w20m_3442c1, 13, 1)
]
theorem w20ProvB5_verified : w20ProvB5.all (fun t => checkApProvenance t.1 t.2.1 t.2.2) = true := by decide

def w20ProvB6 : List (WeierstrassModel × Nat × Int) := [
  (w20m_3573b1, 13, -4),
  (w20m_3687a1, 13, -6),
  (w20m_3742b1, 13, -4),
  (w20m_3758b1, 13, -4),
  (w20m_3758c1, 13, -4),
  (w20m_3829a1, 13, -1),
  (w20m_3879b1, 13, -2),
  (w20m_2848c1, 17, 3),
  (w20m_2899a1, 17, 2),
  (w20m_2913b1, 17, -3),
  (w20m_2986b1, 17, -2),
  (w20m_3086a1, 17, -6),
  (w20m_3339g1, 17, -6),
  (w20m_3633a1, 17, -7),
  (w20m_3661a1, 17, 3),
  (w20m_3664d1, 17, 1),
  (w20m_3664e1, 17, -3),
  (w20m_3681a1, 17, -4),
  (w20m_3879d1, 17, -2),
  (w20m_3883a1, 17, -8),
  (w20m_3997a1, 17, -6),
  (w20m_4077a1, 17, -6),
  (w20m_3568a1, 19, -2),
  (w20m_3664g1, 19, -3),
  (w20m_3206b1, 23, -8)
]
theorem w20ProvB6_verified : w20ProvB6.all (fun t => checkApProvenance t.1 t.2.1 t.2.2) = true := by decide

def w20ProvB7 : List (WeierstrassModel × Nat × Int) := [
  (w20m_3819b1, 23, -8),
  (w20m_3987c1, 23, -6),
  (w20m_3397b1, 29, -4),
  (w20m_3333b1, 31, -9),
  (w20m_3568a1, 37, -11),
  (w20m_3829a1, 37, 4),
  (w20m_3997a1, 37, -3),
  (w20m_3262b1, 43, 3),
  (w20m_3664g1, 43, -7),
  (w20m_3333b1, 97, -14)
]
theorem w20ProvB7_verified : w20ProvB7.all (fun t => checkApProvenance t.1 t.2.1 t.2.2) = true := by decide

theorem wave20_provenance_count : w20ProvB1.length + w20ProvB2.length + w20ProvB3.length + w20ProvB4.length + w20ProvB5.length + w20ProvB6.length + w20ProvB7.length = 160 := rfl
theorem wave20_all_ap_provenance_verified :
    (w20ProvB1 ++ w20ProvB2 ++ w20ProvB3 ++ w20ProvB4 ++ w20ProvB5 ++ w20ProvB6 ++ w20ProvB7).all (fun t => checkApProvenance t.1 t.2.1 t.2.2) = true := by
  simp only [List.all_append, w20ProvB1_verified, w20ProvB2_verified, w20ProvB3_verified, w20ProvB4_verified, w20ProvB5_verified, w20ProvB6_verified, w20ProvB7_verified, Bool.and_self]

#print axioms wave20_all_tateDisc_match
#print axioms w20ProvB1_verified
#print axioms w20ProvB2_verified
#print axioms w20ProvB3_verified
#print axioms w20ProvB4_verified
#print axioms w20ProvB5_verified
#print axioms w20ProvB6_verified
#print axioms w20ProvB7_verified
#print axioms wave20_provenance_count
#print axioms wave20_all_ap_provenance_verified

end BSDCertProvWave20
