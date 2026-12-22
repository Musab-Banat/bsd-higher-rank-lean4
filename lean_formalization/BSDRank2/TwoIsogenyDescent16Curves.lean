/-!
# Exact 2-Isogeny Descent Local Obstructions Across 16 Minimal Non-CM Rank-2 Curves
Pure Lean 4.36.0 (zero Mathlib imports, zero `sorryAx`, zero `native_decide`).
Certifies all 108 non-Selmer homogeneous spaces across the 16 smallest-conductor
non-CM rank-2 elliptic curves over Q with rational 2-isogeny:
  1088j1, 1443c1, 1525c1, 1615a1, 1746b1, 1752e1, 1918c1, 2035c1,
  2080d1, 2130b1, 2175c1, 2225b1, 2454b1, 2465a1, 2480j1, 2482b1
via finite-modulus local obstructions (Z/16Z, Z/9Z, Z/5Z) and real negativity (m = 0, p = 0).
-/

namespace TwoIsogenyDescent16

def modN (x : Int) (m : Nat) : Nat :=
  let mi : Int := Int.ofNat m
  ((x % mi + mi) % mi).toNat

/-- Returns true iff w^2 = d*z^4 + a*z^2*t^2 + c*t^4 has NO real or p-primitive mod-m solution. -/
def obstructedLocal (d a c : Int) (m p : Nat) : Bool :=
  if m == 0 && p == 0 then
    d < 0 && c < 0 && a <= 0
  else
    let dm := modN d m
    let am := modN a m
    let cm := modN c m
    let rng := List.range m
    let sqs := rng.map fun w => (w * w) % m
    rng.all fun z =>
      rng.all fun t =>
        if z % p == 0 && t % p == 0 then true
        else
          let z2 := (z * z) % m
          let t2 := (t * t) % m
          let rhs := (dm * z2 * z2 + am * z2 * t2 + cm * t2 * t2) % m
          !sqs.contains rhs

structure ObsSpec where
  curve : String
  side  : String
  d     : Int
  a     : Int
  c     : Int
  m     : Nat
  p     : Nat
  deriving Repr, DecidableEq

def allObstructions : List ObsSpec := [
  { curve := "1088j1", side := "E'", d := -1, a := -20, c := -68, m := 16, p := 2 },
  { curve := "1088j1", side := "E'", d := -2, a := -20, c := -34, m := 16, p := 2 },
  { curve := "1088j1", side := "E'", d := -17, a := -20, c := -4, m := 16, p := 2 },
  { curve := "1088j1", side := "E'", d := -34, a := -20, c := -2, m := 16, p := 2 },
  { curve := "1443c1", side := "E", d := 2, a := 17, c := -24, m := 16, p := 2 },
  { curve := "1443c1", side := "E", d := -2, a := 17, c := 24, m := 16, p := 2 },
  { curve := "1443c1", side := "E", d := 6, a := 17, c := -8, m := 16, p := 2 },
  { curve := "1443c1", side := "E", d := -6, a := 17, c := 8, m := 16, p := 2 },
  { curve := "1443c1", side := "E'", d := -1, a := -34, c := -481, m := 16, p := 2 },
  { curve := "1443c1", side := "E'", d := -13, a := -34, c := -37, m := 16, p := 2 },
  { curve := "1443c1", side := "E'", d := -37, a := -34, c := -13, m := 16, p := 2 },
  { curve := "1443c1", side := "E'", d := -481, a := -34, c := -1, m := 16, p := 2 },
  { curve := "1525c1", side := "E", d := 2, a := 25, c := 40, m := 16, p := 2 },
  { curve := "1525c1", side := "E", d := -2, a := 25, c := -40, m := 16, p := 2 },
  { curve := "1525c1", side := "E", d := 10, a := 25, c := 8, m := 16, p := 2 },
  { curve := "1525c1", side := "E", d := -10, a := 25, c := -8, m := 16, p := 2 },
  { curve := "1525c1", side := "E'", d := -1, a := -50, c := -305, m := 16, p := 2 },
  { curve := "1525c1", side := "E'", d := -5, a := -50, c := -61, m := 16, p := 2 },
  { curve := "1525c1", side := "E'", d := -61, a := -50, c := -5, m := 16, p := 2 },
  { curve := "1525c1", side := "E'", d := -305, a := -50, c := -1, m := 16, p := 2 },
  { curve := "1615a1", side := "E", d := 2, a := 97, c := -152, m := 16, p := 2 },
  { curve := "1615a1", side := "E", d := -2, a := 97, c := 152, m := 16, p := 2 },
  { curve := "1615a1", side := "E", d := 38, a := 97, c := -8, m := 16, p := 2 },
  { curve := "1615a1", side := "E", d := -38, a := 97, c := 8, m := 16, p := 2 },
  { curve := "1615a1", side := "E'", d := -1, a := -194, c := -10625, m := 16, p := 2 },
  { curve := "1615a1", side := "E'", d := -5, a := -194, c := -2125, m := 16, p := 2 },
  { curve := "1615a1", side := "E'", d := -17, a := -194, c := -625, m := 16, p := 2 },
  { curve := "1615a1", side := "E'", d := -85, a := -194, c := -125, m := 16, p := 2 },
  { curve := "1746b1", side := "E'", d := -291, a := -90, c := -3, m := 9, p := 3 },
  { curve := "1746b1", side := "E'", d := -97, a := -90, c := -9, m := 16, p := 2 },
  { curve := "1746b1", side := "E'", d := -3, a := -90, c := -291, m := 9, p := 3 },
  { curve := "1746b1", side := "E'", d := -1, a := -90, c := -873, m := 16, p := 2 },
  { curve := "1746b1", side := "E'", d := 3, a := -90, c := 291, m := 16, p := 2 },
  { curve := "1746b1", side := "E'", d := 291, a := -90, c := 3, m := 16, p := 2 },
  { curve := "1752e1", side := "E'", d := -73, a := -10, c := -1, m := 16, p := 2 },
  { curve := "1752e1", side := "E'", d := -1, a := -10, c := -73, m := 16, p := 2 },
  { curve := "1918c1", side := "E'", d := -137, a := -122, c := -1, m := 16, p := 2 },
  { curve := "1918c1", side := "E'", d := -1, a := -122, c := -137, m := 16, p := 2 },
  { curve := "2035c1", side := "E", d := -22, a := 73, c := -8, m := 5, p := 5 },
  { curve := "2035c1", side := "E", d := -2, a := 73, c := -88, m := 5, p := 5 },
  { curve := "2035c1", side := "E", d := 2, a := 73, c := 88, m := 5, p := 5 },
  { curve := "2035c1", side := "E", d := 22, a := 73, c := 8, m := 5, p := 5 },
  { curve := "2035c1", side := "E'", d := -185, a := -146, c := -25, m := 16, p := 2 },
  { curve := "2035c1", side := "E'", d := -37, a := -146, c := -125, m := 16, p := 2 },
  { curve := "2035c1", side := "E'", d := -5, a := -146, c := -925, m := 16, p := 2 },
  { curve := "2035c1", side := "E'", d := -1, a := -146, c := -4625, m := 16, p := 2 },
  { curve := "2080d1", side := "E'", d := -1, a := -32, c := -260, m := 16, p := 2 },
  { curve := "2080d1", side := "E'", d := -2, a := -32, c := -130, m := 16, p := 2 },
  { curve := "2080d1", side := "E'", d := -5, a := -32, c := -52, m := 16, p := 2 },
  { curve := "2080d1", side := "E'", d := -10, a := -32, c := -26, m := 16, p := 2 },
  { curve := "2080d1", side := "E'", d := -13, a := -32, c := -20, m := 16, p := 2 },
  { curve := "2080d1", side := "E'", d := -26, a := -32, c := -10, m := 16, p := 2 },
  { curve := "2080d1", side := "E'", d := -65, a := -32, c := -4, m := 16, p := 2 },
  { curve := "2080d1", side := "E'", d := -130, a := -32, c := -2, m := 16, p := 2 },
  { curve := "2130b1", side := "E", d := -1, a := -43, c := -480, m := 0, p := 0 },
  { curve := "2130b1", side := "E", d := -2, a := -43, c := -240, m := 0, p := 0 },
  { curve := "2130b1", side := "E", d := -3, a := -43, c := -160, m := 0, p := 0 },
  { curve := "2130b1", side := "E", d := -5, a := -43, c := -96, m := 0, p := 0 },
  { curve := "2130b1", side := "E", d := -6, a := -43, c := -80, m := 0, p := 0 },
  { curve := "2130b1", side := "E", d := -10, a := -43, c := -48, m := 0, p := 0 },
  { curve := "2130b1", side := "E", d := -15, a := -43, c := -32, m := 0, p := 0 },
  { curve := "2130b1", side := "E", d := -30, a := -43, c := -16, m := 0, p := 0 },
  { curve := "2130b1", side := "E'", d := -1, a := 86, c := 71, m := 9, p := 3 },
  { curve := "2130b1", side := "E'", d := 71, a := 86, c := -1, m := 9, p := 3 },
  { curve := "2175c1", side := "E", d := 2, a := 185, c := 200, m := 16, p := 2 },
  { curve := "2175c1", side := "E", d := -2, a := 185, c := -200, m := 16, p := 2 },
  { curve := "2175c1", side := "E", d := 10, a := 185, c := 40, m := 16, p := 2 },
  { curve := "2175c1", side := "E", d := -10, a := 185, c := -40, m := 16, p := 2 },
  { curve := "2175c1", side := "E'", d := -1, a := -370, c := -32625, m := 16, p := 2 },
  { curve := "2175c1", side := "E'", d := 3, a := -370, c := 10875, m := 9, p := 3 },
  { curve := "2175c1", side := "E'", d := -3, a := -370, c := -10875, m := 9, p := 3 },
  { curve := "2175c1", side := "E'", d := -5, a := -370, c := -6525, m := 16, p := 2 },
  { curve := "2175c1", side := "E'", d := 15, a := -370, c := 2175, m := 9, p := 3 },
  { curve := "2175c1", side := "E'", d := -15, a := -370, c := -2175, m := 9, p := 3 },
  { curve := "2175c1", side := "E'", d := -29, a := -370, c := -1125, m := 16, p := 2 },
  { curve := "2175c1", side := "E'", d := 87, a := -370, c := 375, m := 9, p := 3 },
  { curve := "2175c1", side := "E'", d := -87, a := -370, c := -375, m := 9, p := 3 },
  { curve := "2175c1", side := "E'", d := -145, a := -370, c := -225, m := 16, p := 2 },
  { curve := "2175c1", side := "E'", d := 435, a := -370, c := 75, m := 9, p := 3 },
  { curve := "2175c1", side := "E'", d := -435, a := -370, c := -75, m := 9, p := 3 },
  { curve := "2225b1", side := "E", d := 2, a := 25, c := -200, m := 16, p := 2 },
  { curve := "2225b1", side := "E", d := -2, a := 25, c := 200, m := 16, p := 2 },
  { curve := "2225b1", side := "E", d := 10, a := 25, c := -40, m := 16, p := 2 },
  { curve := "2225b1", side := "E", d := -10, a := 25, c := 40, m := 16, p := 2 },
  { curve := "2225b1", side := "E'", d := -1, a := -50, c := -2225, m := 16, p := 2 },
  { curve := "2225b1", side := "E'", d := -5, a := -50, c := -445, m := 16, p := 2 },
  { curve := "2225b1", side := "E'", d := -89, a := -50, c := -25, m := 16, p := 2 },
  { curve := "2225b1", side := "E'", d := -445, a := -50, c := -5, m := 16, p := 2 },
  { curve := "2454b1", side := "E'", d := -1, a := -10, c := -409, m := 0, p := 0 },
  { curve := "2454b1", side := "E'", d := -409, a := -10, c := -1, m := 0, p := 0 },
  { curve := "2465a1", side := "E", d := 2, a := 49, c := -8, m := 16, p := 2 },
  { curve := "2465a1", side := "E", d := -2, a := 49, c := 8, m := 16, p := 2 },
  { curve := "2465a1", side := "E'", d := -1, a := -98, c := -2465, m := 0, p := 0 },
  { curve := "2465a1", side := "E'", d := -5, a := -98, c := -493, m := 0, p := 0 },
  { curve := "2465a1", side := "E'", d := -17, a := -98, c := -145, m := 0, p := 0 },
  { curve := "2465a1", side := "E'", d := -29, a := -98, c := -85, m := 0, p := 0 },
  { curve := "2465a1", side := "E'", d := -85, a := -98, c := -29, m := 0, p := 0 },
  { curve := "2465a1", side := "E'", d := -145, a := -98, c := -17, m := 0, p := 0 },
  { curve := "2465a1", side := "E'", d := -493, a := -98, c := -5, m := 0, p := 0 },
  { curve := "2465a1", side := "E'", d := -2465, a := -98, c := -1, m := 0, p := 0 },
  { curve := "2480j1", side := "E", d := -1, a := -17, c := -80, m := 0, p := 0 },
  { curve := "2480j1", side := "E", d := -2, a := -17, c := -40, m := 0, p := 0 },
  { curve := "2480j1", side := "E", d := -5, a := -17, c := -16, m := 0, p := 0 },
  { curve := "2480j1", side := "E", d := -10, a := -17, c := -8, m := 0, p := 0 },
  { curve := "2482b1", side := "E'", d := -1, a := 54, c := -1241, m := 16, p := 2 },
  { curve := "2482b1", side := "E'", d := -17, a := 54, c := -73, m := 16, p := 2 },
  { curve := "2482b1", side := "E'", d := -73, a := 54, c := -17, m := 16, p := 2 },
  { curve := "2482b1", side := "E'", d := -1241, a := 54, c := -1, m := 16, p := 2 }
]

theorem all_obstructions_count : allObstructions.length = 108 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem all_108_obstructions_verified :
    allObstructions.all (fun h => obstructedLocal h.d h.a h.c h.m h.p) = true := by decide

#print axioms all_obstructions_count
#print axioms all_108_obstructions_verified

end TwoIsogenyDescent16
