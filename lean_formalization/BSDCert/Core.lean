/-!
# Strong p-adic BSD 5-Gate Certificate Core (Pure Lean 4.36.0)

Zero Mathlib imports, zero `WellFounded.fix`, zero `native_decide`, zero `sorryAx`.
Provides the `FiveGateCert` record, structural-recursion LSB-first modular
exponentiation (`powModBits`), Legendre symbol (`legendre`), and the
kernel-decidable `checkCert` verifier with anomalous-prime support.

Generated deterministically by `gen_batched_lean436.py`.
-/

namespace BSDCert

/-- Convert a `Nat` to an LSB-first bit list via structural recursion on `fuel` (zero `WellFounded.fix`). -/
def toBitsAux : Nat → Nat → List Bool
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n => (n % 2 == 1) :: toBitsAux fuel (n / 2)

/-- LSB-first binary expansion of `n`. -/
def toBits (n : Nat) : List Bool := toBitsAux n n

/-- Modular exponentiation via structural recursion over LSB-first bits (zero `WellFounded.fix`). -/
def powModBits (base : Nat) : List Bool → Nat → Nat → Nat
  | [], _, acc => acc
  | b :: bs, m, acc =>
    let acc' := if b then (acc * base) % m else acc
    powModBits ((base * base) % m) bs m acc'

/-- Compute `base ^ exp mod m` purely with structural recursion. -/
def powMod (base exp m : Nat) : Nat :=
  if m ≤ 1 then 0 else powModBits (base % m) (toBits exp) m 1

/-- Non-negative residue `a mod p` in `{0, ..., p - 1}`. -/
def modPos (a : Int) (p : Nat) : Nat :=
  let m : Int := Int.ofNat p
  ((a % m + m) % m).toNat

/-- Legendre symbol `(a / p)` for odd prime `p`, returning `0`, `1`, or `-1`. -/
def legendre (a : Int) (p : Nat) : Int :=
  let r := modPos a p
  if r == 0 then 0
  else
    let e := powMod r ((p - 1) / 2) p
    if e == 1 then 1 else if e == p - 1 then -1 else 0

/-- 5-Gate non-CM `p`-adic BSD certificate record with anomalous-prime flag. -/
structure FiveGateCert where
  label    : String
  N        : Nat
  rank     : Nat
  p        : Nat
  ap       : Int
  tam      : Nat
  tors     : Nat
  isom     : Nat
  l1       : Nat
  al1      : Int
  l2       : Nat
  al2      : Int
  l3       : Nat
  al3      : Int
  satDet   : Nat
  vLp      : Nat
  vReg     : Nat
  ratioMod : Nat
  anom     : Bool
  deriving Repr, DecidableEq

/-- Kernel-decidable verification of all finite arithmetic gates (including anomalous support). -/
def vpAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, n, p => if p > 1 && n > 0 && n % p == 0 then 1 + vpAux fuel (n / p) p else 0

def vpNat (n p : Nat) : Nat := vpAux 20 n p

def checkCert (c : FiveGateCert) : Bool :=
  let p := c.p
  let vtam := vpNat c.tam p
  let g0_base :=
    p ≥ 5 &&
    c.N % p != 0 &&
    modPos c.ap p != 0 &&
    c.tors % p != 0 &&
    c.isom == 1
  let g0_anom :=
    if c.anom then modPos (Int.ofNat (p + 1) - c.ap) p == 0
    else modPos (Int.ofNat (p + 1) - c.ap) p != 0
  let d1 : Int := c.al1 * c.al1 - 4 * Int.ofNat c.l1
  let d2 : Int := c.al2 * c.al2 - 4 * Int.ofNat c.l2
  let g1_nonsplit := legendre d1 p == -1 && modPos c.al1 p != 0
  let g1_split    := legendre d2 p == 1  && modPos c.al2 p != 0
  let invL3 := powMod (c.l3 % p) (p - 2) p
  let al3m  := modPos c.al3 p
  let u3    := (((al3m * al3m) % p) * invL3) % p
  let poly  := (u3 * u3 + 1 + p * 3 - 3 * u3) % p
  let g1_exc := u3 != 0 && u3 != 1 && u3 != 2 && u3 != 4 && poly != 0
  let g2_sat := c.satDet % p != 0
  let g5_val := c.vLp == c.vReg + (if c.anom then 2 else 0) + vtam
  let g5_rat := c.ratioMod == 1
  g0_base && g0_anom && g1_nonsplit && g1_split && g1_exc && g2_sat && g5_val && g5_rat

/-- Combinator lemma to compose batch verification theorems without kernel re-evaluation. -/
theorem all_append_true {α : Type} (pred : α → Bool) (xs ys : List α)
    (hx : xs.all pred = true) (hy : ys.all pred = true) :
    (xs ++ ys).all pred = true := by
  rw [List.all_append, hx, hy]
  rfl

/-- Combinator lemma to compose batch lengths without unfolding list literals. -/
theorem length_append_eq {α : Type} (xs ys : List α) {m n : Nat}
    (hx : xs.length = m) (hy : ys.length = n) :
    (xs ++ ys).length = m + n := by
  rw [List.length_append, hx, hy]

end BSDCert
