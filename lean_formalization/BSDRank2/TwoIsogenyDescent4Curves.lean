/-!
# Exact 2-Isogeny Descent Local Obstructions over Z/16Z (4 Rank-2 Non-CM Curves)
Pure Lean 4.36.0 (zero Mathlib imports, zero `sorryAx`, zero `native_decide`).
Certifies all 28 non-Selmer homogeneous spaces across the 4 smallest-conductor
non-CM rank-2 elliptic curves over Q with rational 2-isogeny:
  1088j1, 1443c1, 1525c1, 1615a1
showing every non-Selmer homogeneous space w^2 = d*z^4 + a*z^2*t^2 + c*t^4 has
no primitive solution (not both z, t even) modulo 16.
-/

namespace TwoIsogenyDescent4

def mod16 (x : Int) : Nat := ((x % 16 + 16) % 16).toNat

/-- Returns true iff w^2 = d*z^4 + a*z^2*t^2 + c*t^4 has NO primitive solution mod 16. -/
def obstructedMod16 (d a c : Int) : Bool :=
  let dm := mod16 d
  let am := mod16 a
  let cm := mod16 c
  let zs := List.range 16
  zs.all fun z =>
    zs.all fun t =>
      if z % 2 == 0 && t % 2 == 0 then true
      else
        let z2 := (z * z) % 16
        let t2 := (t * t) % 16
        let rhs := (dm * z2 * z2 + am * z2 * t2 + cm * t2 * t2) % 16
        zs.all fun w => (w * w) % 16 != rhs

structure HomSpace where
  curve : String
  d     : Int
  a     : Int
  c     : Int
  deriving Repr, DecidableEq

def allObstructions : List HomSpace := [
  { curve := "1088j1_Ep", d := -1, a := -20, c := -68 },
  { curve := "1088j1_Ep", d := -2, a := -20, c := -34 },
  { curve := "1088j1_Ep", d := -17, a := -20, c := -4 },
  { curve := "1088j1_Ep", d := -34, a := -20, c := -2 },
  { curve := "1443c1_E", d := 2, a := 17, c := -24 },
  { curve := "1443c1_E", d := -2, a := 17, c := 24 },
  { curve := "1443c1_E", d := 6, a := 17, c := -8 },
  { curve := "1443c1_E", d := -6, a := 17, c := 8 },
  { curve := "1443c1_Ep", d := -1, a := -34, c := -481 },
  { curve := "1443c1_Ep", d := -13, a := -34, c := -37 },
  { curve := "1443c1_Ep", d := -37, a := -34, c := -13 },
  { curve := "1443c1_Ep", d := -481, a := -34, c := -1 },
  { curve := "1525c1_E", d := 2, a := 25, c := 40 },
  { curve := "1525c1_E", d := -2, a := 25, c := -40 },
  { curve := "1525c1_E", d := 10, a := 25, c := 8 },
  { curve := "1525c1_E", d := -10, a := 25, c := -8 },
  { curve := "1525c1_Ep", d := -1, a := -50, c := -305 },
  { curve := "1525c1_Ep", d := -5, a := -50, c := -61 },
  { curve := "1525c1_Ep", d := -61, a := -50, c := -5 },
  { curve := "1525c1_Ep", d := -305, a := -50, c := -1 },
  { curve := "1615a1_E", d := 2, a := 97, c := -152 },
  { curve := "1615a1_E", d := -2, a := 97, c := 152 },
  { curve := "1615a1_E", d := 38, a := 97, c := -8 },
  { curve := "1615a1_E", d := -38, a := 97, c := 8 },
  { curve := "1615a1_Ep", d := -1, a := -194, c := -10625 },
  { curve := "1615a1_Ep", d := -5, a := -194, c := -2125 },
  { curve := "1615a1_Ep", d := -17, a := -194, c := -625 },
  { curve := "1615a1_Ep", d := -85, a := -194, c := -125 }
]

theorem all_obstructions_count : allObstructions.length = 28 := rfl

theorem all_28_obstructions_mod16 :
    allObstructions.all (fun h => obstructedMod16 h.d h.a h.c) = true := by decide

#print axioms all_obstructions_count
#print axioms all_28_obstructions_mod16

end TwoIsogenyDescent4
