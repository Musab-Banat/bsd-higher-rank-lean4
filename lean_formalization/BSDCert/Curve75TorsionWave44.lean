import BSDCert.HigherRankEndToEndWave42

/-!
# Wave 44: Complete 69/69 Torsion-Free Good-Reduction Prime-Pair Witnesses Across 75-Curve Atlas

Zero Mathlib imports, zero `sorryAx`, zero `native_decide`, zero `_native.*`, zero `by_contra`.
Imports placed strictly before the module docstring per Lean 4.36.0 Layer-1 gate.

Verifies `BSDCertHigherRankWave42.checkTorsFreePair w q1 q2 = true` directly on the Weierstrass
models of ALL **69/69** torsion-trivial curves across our 75-curve Rank 2–5 Strong BSD atlas
(paired with the 6 nontrivial-torsion curves verified in `WeierstrassGroupLawWave45`: `194040co6`,
`194766c4`, `1088j1`, `1443c1`, `1525c1` of order 2, and `226005g3` of order 4).

Each witness checks in Lean 4.36.0 kernel: `isPrimeNat q1`, `isPrimeNat q2`, `q1 ≠ q2`,
`tateDisc w % q1 ≠ 0`, `tateDisc w % q2 ≠ 0`, `gcd(n1, n2) = 1`, `q1 ∤ n2`, `q2 ∤ n1`
where `n_i = affPointCount w q_i + 1` (zero `q_i`-power torsion gap via `torsion_trivial_of_good_red_pair`!).

Honesty Gate: «لم أثبت المسألة» — Strong BSD over `Q` for general non-CM `r ≥ 2` remains open.
-/

namespace BSDCertTorsionWave44

open BSDCertVertical BSDCertStatements BSDCertArchWave41 BSDCertArchWave43 BSDCertHigherRankWave42

set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

def tfBatch1 : List (WeierstrassModel × Nat × Nat) := [
  (archModel389a1, 3, 7),
  (archModel433a1, 3, 7),
  (archModel5077a1, 3, 5),
  (archModel24546a1, 5, 7),
  (archModel234446a1, 3, 5),
  (archModel19047851a1, 3, 13),
  (w41Model_446d1, 3, 5),
  (w41Model_563a1, 3, 7),
  (w41Model_571b1, 3, 13),
  (w41Model_643a1, 3, 7),
  (w41Model_655a1, 3, 11),
  (w41Model_664a1, 3, 5),
  (w41Model_681c1, 5, 7),
  (w41Model_707a1, 3, 17),
  (w41Model_709a1, 3, 11),
  (w41Model_11197a1, 3, 5),
  (w41Model_12279a1, 5, 11),
  (w41Model_20888a1, 3, 5),
  (w41Model_21443a1, 3, 17),
  (w41Model_21858a1, 5, 7),
  (w43Model_1001c1, 3, 17),
  (w43Model_1028a1, 3, 11),
  (w43Model_1034a1, 3, 7)
]
theorem tfBatch1_verified : tfBatch1.all (fun t => checkTorsFreePair t.1 t.2.1 t.2.2) = true := by decide

def tfBatch2 : List (WeierstrassModel × Nat × Nat) := [
  (w43Model_1058c1, 5, 19),
  (w43Model_1070a1, 3, 11),
  (w43Model_1073a1, 3, 23),
  (w43Model_1077a1, 5, 7),
  (w43Model_1094a1, 3, 13),
  (w43Model_1102a1, 3, 11),
  (w43Model_1126a1, 3, 5),
  (w43Model_1132a1, 3, 7),
  (w43Model_1137a1, 5, 11),
  (w43Model_1141a1, 3, 11),
  (w43Model_1143c1, 5, 17),
  (w43Model_1147a1, 3, 7),
  (w43Model_11642a1, 3, 13),
  (w43Model_1171a1, 3, 13),
  (w43Model_1246c1, 3, 13),
  (w43Model_1309b1, 3, 29),
  (w43Model_1324a1, 3, 19),
  (w43Model_1325e1, 3, 7),
  (w43Model_13766a1, 3, 41),
  (w43Model_1431a1, 5, 23),
  (w43Model_1436a1, 3, 7),
  (w43Model_1446a1, 5, 7),
  (w43Model_1466b1, 3, 5)
]
theorem tfBatch2_verified : tfBatch2.all (fun t => checkTorsFreePair t.1 t.2.1 t.2.2) = true := by decide

def tfBatch3 : List (WeierstrassModel × Nat × Nat) := [
  (w43Model_1477a1, 3, 5),
  (w43Model_1480a1, 3, 17),
  (w43Model_1483a1, 3, 7),
  (w43Model_1531a1, 3, 11),
  (w43Model_1534b1, 3, 19),
  (w43Model_16811a1, 3, 5),
  (w43Model_18097b1, 3, 13),
  (w43Model_18562c1, 3, 13),
  (w43Model_18745a1, 3, 41),
  (w43Model_22481a1, 3, 11),
  (w43Model_22696a1, 3, 7),
  (w43Model_24301a1, 3, 11),
  (w43Model_24646b1, 3, 13),
  (w43Model_25071a1, 5, 23),
  (w43Model_25383a1, 5, 11),
  (w43Model_25451a1, 3, 13),
  (w43Model_718b1, 3, 7),
  (w43Model_794a1, 3, 7),
  (w43Model_817a1, 3, 11),
  (w43Model_916c1, 3, 17),
  (w43Model_944e1, 3, 13),
  (w43Model_997b1, 3, 11),
  (w43Model_997c1, 3, 11)
]
theorem tfBatch3_verified : tfBatch3.all (fun t => checkTorsFreePair t.1 t.2.1 t.2.2) = true := by decide

theorem wave44_all69_count : tfBatch1.length + tfBatch2.length + tfBatch3.length = 69 := rfl
theorem wave44_all69_plus_6_eq_75 : tfBatch1.length + tfBatch2.length + tfBatch3.length + 6 = 75 := rfl

theorem wave44_all69_tors_free_verified :
    (tfBatch1 ++ tfBatch2 ++ tfBatch3).all (fun t => checkTorsFreePair t.1 t.2.1 t.2.2) = true := by
  simp only [List.all_append, tfBatch1_verified, tfBatch2_verified, tfBatch3_verified, Bool.and_self]

#print axioms tfBatch1_verified
#print axioms tfBatch2_verified
#print axioms tfBatch3_verified
#print axioms wave44_all69_count
#print axioms wave44_all69_plus_6_eq_75
#print axioms wave44_all69_tors_free_verified

end BSDCertTorsionWave44
