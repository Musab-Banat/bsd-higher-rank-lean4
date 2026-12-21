/-
  BSDRank2/BirchFrickeMTTCAP.lean
  ===============================
  Phase VIII (v7.0.0) — In-Kernel Birch-Fricke U_p & MTT Derivation (Ranks 3, 4, 5):
  Auto-generated from `src/cpp/birch_mtt_general --dump-sym`.
  Re-derives the level-`n = 3` exact `U_p` distribution relations AND exact Mazur-Tate-Teitelbaum
  coefficients `(-c_inf * c_j / scale) (mod p^3)` (for `disc > 0`, `scale = 1`; for `disc < 0`,
  `scale = 2` so `expected` holds `-c_j (mod p^3)`) strictly inside Lean 4.36.0's kernel (`by decide`,
  0 Mathlib, 0 `sorry`, 0 `Lean.ofReduceBool`, 0 custom axioms) for:
    - `24546a1@5`    (Rank-3 double zero, `n=3`, `q=125`, `20/20 U_5`, `c3=75=3*5^2`)
    - `24301a1@5`    (Rank-3 degenerate,  `n=3`, `q=125`, `20/20 U_5`, `c3=60=12*5`)
    - `234446a1@7`   (Minimal Rank-4,     `n=3`, `q=343`, `42/42 U_7`, `c4=7=1*7`)
    - `19047851a1@5` (Minimal Rank-5,     `n=3`, `q=125`, `20/20 U_5`, `c5=40=8*5`)
-/

namespace BSDRank2

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

def bfIsPrimeNat (p : Nat) : Bool :=
  if p < 2 then false
  else
    let rec loop (d fuel : Nat) : Bool :=
      match fuel with
      | 0 => true
      | f + 1 =>
        if d * d > p then true
        else if p % d == 0 then false
        else loop (d + 1) f
    loop 2 p

def bfModPos (a : Int) (m : Nat) : Nat :=
  if m == 0 then 0 else ((a % (m : Int) + (m : Int)) % (m : Int)).toNat
def bfPowMod (b e m : Nat) : Nat :=
  let rec go (base exp acc fuel : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | f + 1 => if exp == 0 then acc else go ((base * base) % m) (exp / 2) (if exp % 2 == 1 then (acc * base) % m else acc) f
  if m <= 1 then 0 else go (b % m) e 1 (e + 1)
def bfInvMod (a m : Nat) : Nat :=
  let rec go (t newt r newr : Int) (fuel : Nat) : Int :=
    match fuel with
    | 0 => t
    | f + 1 => if newr == 0 then t else
      let q := r / newr
      go newt (t - q * newt) newr (r - q * newr) f
  bfModPos (go 0 1 m a (2 * m + 4)) m
def bfBinomNat (n k : Nat) : Nat :=
  let rec go (i acc fuel : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | f + 1 => if i >= k then acc else go (i + 1) (acc * (n - i) / (i + 1)) f
  go 0 1 k

/-- Index into compressed coprime-to-p residue array (stored in ascending order). -/
def bfLookup (p q : Nat) (arr : Array Int) (a : Nat) : Int :=
  if q == 1 then arr.getD 0 0
  else
    let r := a % q
    if r == 0 || r % p == 0 then 0
    else
      let idx := r - r / p - 1
      arr.getD idx 0

/-- Exact integer U_p distribution audit: sum_{k=0}^{p-1} [a + k*q1]_+ = ap*[a/q1]_+ - [a/q2]_+. -/
def checkEvenSym (p q : Nat) (arr : Array Int) : Bool :=
  if q == 1 then arr.size == 1
  else
    arr.size == q - q / p &&
    (List.range (q / 2 + 1)).all fun a =>
      if a == 0 || a % p == 0 then true
      else bfLookup p q arr a == bfLookup p q arr (q - a)

def checkUpDistribution (p n : Nat) (ap : Int) (s0 s1 s2 : Array Int) : Bool :=
  if n < 2 then false
  else
    let q0 := p ^ n
    let q1 := q0 / p
    let q2 := q1 / p
    let shapesOk := checkEvenSym p q0 s0 && checkEvenSym p q1 s1 && checkEvenSym p q2 s2
    let upOk := (List.range q1).all fun a =>
      if a == 0 || a % p == 0 then true
      else
        let lhs := (List.range p).foldl (fun acc k => acc + bfLookup p q0 s0 (a + k * q1)) 0
        let rhs := ap * bfLookup p q1 s1 a - bfLookup p q2 s2 a
        lhs == rhs
    shapesOk && upOk

/-- Build log_{1+p}(u) table mod p^n for 1-units u = 1 + p*idx. -/
def bfBuildDlog (p n : Nat) : Array Nat :=
  let q := p ^ n
  let ordG := q / p
  let g := (1 + p) % q
  let rec go (k pw : Nat) (arr : Array Nat) (fuel : Nat) : Array Nat :=
    match fuel with
    | 0 => arr
    | f + 1 =>
      let arr' := arr.setIfInBounds ((pw - 1) / p) k
      go (k + 1) ((pw * g) % q) arr' f
  go 0 1 (Array.replicate ordG 0) ordG

/-- Exact Mazur-Tate-Teitelbaum coefficient derivation mod p^n from integer symbols. -/
def bfMTTCoeffs (p n r scale alpha : Nat) (s0 s1 : Array Int) : List Nat :=
  let q := p ^ n
  let q1 := q / p
  let ordG := q1
  let invA := bfInvMod alpha q
  let invAn := bfPowMod invA n q
  let invAn1 := (invAn * invA) % q
  let invSc := bfInvMod scale q
  let dlog := bfBuildDlog p n
  let raw := (List.range q).foldl (fun (acc : Array Nat) a =>
    if a == 0 || a % p == 0 then acc
    else
      let teich := bfPowMod a ordG q
      let u := (a * bfInvMod teich q) % q
      let k := dlog.getD ((u - 1) / p) 0
      let m1 := bfModPos (bfLookup p q s0 a) q
      let m2 := bfModPos (bfLookup p q1 s1 a) q
      let mu := (invAn * m1 + q - (invAn1 * m2) % q) % q
      (List.range (r + 1)).foldl (fun acc2 j =>
        let addv := (mu * (bfBinomNat k j % q)) % q
        acc2.setIfInBounds j ((acc2.getD j 0 + addv) % q)) acc
  ) (Array.replicate (r + 1) 0)
  raw.toList.map (fun c => (c * invSc) % q)

structure BirchFrickeMTTCert where
  label    : String
  r        : Nat
  p        : Nat
  nLvl     : Nat
  ap       : Int
  scale    : Nat
  alpha    : Nat
  s0       : Array Int
  s1       : Array Int
  s2       : Array Int
  expected : List Nat

def BirchFrickeMTTCert.isValid (C : BirchFrickeMTTCert) : Bool :=
  let q := C.p ^ C.nLvl
  let pInt : Int := C.p
  let paramsOk := C.p >= 5 && bfIsPrimeNat C.p && C.nLvl >= 2 &&
                  bfModPos C.ap C.p != 0 && C.scale % C.p != 0 &&
                  ((C.scale % q) * bfInvMod C.scale q) % q == 1 &&
                  ((C.alpha % q) * bfInvMod C.alpha q) % q == 1
  let hensel := bfModPos ((C.alpha : Int) * (C.alpha : Int) - C.ap * (C.alpha : Int) + pInt) q == 0 &&
                C.alpha % C.p == bfModPos C.ap C.p
  let upOk := checkUpDistribution C.p C.nLvl C.ap C.s0 C.s1 C.s2
  let derived := bfMTTCoeffs C.p C.nLvl C.r C.scale C.alpha C.s0 C.s1
  paramsOk && hensel && upOk && (derived == C.expected)

def bfCert_24546a1_p5 : BirchFrickeMTTCert :=
  { label := "24546a1", r := 3, p := 5, nLvl := 3, ap := -3, scale := 2, alpha := 32
    s0 := #[1, -1, -2, 1, -1, -1, 0, 2, -1, 0, 0, 0, -2, 1, 0, -1, 1, 0, 1, 1, -2, -2, -1, -2, 0, 1, 1, 0, -1, 0, 3, 0, 0, -1, -1, 2, 0, 2, 2, 0, 0, 0, 1, 0, 0, 1, -1, 0, 2, -3, -3, 2, 0, -1, 1, 0, 0, 1, 0, 0, 0, 2, 2, 0, 2, -1, -1, 0, 0, 3, 0, -1, 0, 1, 1, 0, -2, -1, -2, -2, 1, 1, 0, 1, -1, 0, 1, -2, 0, 0, 0, -1, 2, 0, -1, -1, 1, -2, -1, 1]
    s1 := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    s2 := #[0, 0, 0, 0]
    expected := [0, 50, 100, 75] }
theorem bfCert_24546a1_p5_valid : bfCert_24546a1_p5.isValid = true := by decide

def bfCert_24301a1_p5 : BirchFrickeMTTCert :=
  { label := "24301a1", r := 3, p := 5, nLvl := 3, ap := -2, scale := 2, alpha := 113
    s0 := #[2, 0, -3, 0, 1, 0, -2, 1, 0, 0, 0, -3, -1, -2, -3, 0, 2, 0, 0, 0, -4, 2, -1, -1, -1, 3, 1, -1, 1, 0, 0, 1, 0, 0, -1, -2, -2, 2, 0, -2, 4, 0, 2, 1, 2, 1, 3, 3, -1, -2, -2, -1, 3, 3, 1, 2, 1, 2, 0, 4, -2, 0, 2, -2, -2, -1, 0, 0, 1, 0, 0, 1, -1, 1, 3, -1, -1, -1, 2, -4, 0, 0, 0, 2, 0, -3, -2, -1, -3, 0, 0, 0, 1, -2, 0, 1, 0, -3, 0, 2]
    s1 := #[0, -1, 0, 0, 0, 0, 0, -1, 1, 1, 1, 1, -1, 0, 0, 0, 0, 0, -1, 0]
    s2 := #[0, 0, 0, 0]
    expected := [0, 100, 75, 60] }
theorem bfCert_24301a1_p5_valid : bfCert_24301a1_p5.isValid = true := by decide

def bfCert_234446a1_p7 : BirchFrickeMTTCert :=
  { label := "234446a1", r := 4, p := 7, nLvl := 3, ap := -5, scale := 1, alpha := 16
    s0 := #[1, -4, 1, 4, 3, 4, -6, 0, 3, 2, -4, 3, -1, 5, 2, -1, 6, -6, 2, 1, 3, -4, -4, 1, -4, -6, 1, 1, 0, 2, 4, 0, -7, -6, 4, -8, -10, -7, -2, 4, -1, 0, -3, -8, 4, -6, 1, 2, 2, 5, 2, 7, 1, -4, -7, -2, -5, 3, -2, -3, 0, -3, -5, -5, 0, 1, 4, -6, -5, -2, 1, 1, -5, 9, -2, 4, -6, 4, -1, 0, -3, -10, -6, -1, -5, 5, -1, 2, 0, 1, 3, -8, -8, -5, -3, -4, -5, 0, 3, -3, 4, 2, -5, 6, 1, 4, 9, 3, 9, 6, 10, 0, 3, 7, -5, 1, 1, 3, -1, 2, 4, -2, -4, 2, 4, 10, 3, 0, 10, 9, 5, 10, 3, -4, 2, -1, 6, 1, -2, -7, 1, 0, -2, -2, -2, 1, -4, -4, 1, -2, -2, -2, 0, 1, -7, -2, 1, 6, -1, 2, -4, 3, 10, 5, 9, 10, 0, 3, 10, 4, 2, -4, -2, 4, 2, -1, 3, 1, 1, -5, 7, 3, 0, 10, 6, 9, 3, 9, 4, 1, 6, -5, 2, 4, -3, 3, 0, -5, -4, -3, -5, -8, -8, 3, 1, 0, 2, -1, 5, -5, -1, -6, -10, -3, 0, -1, 4, -6, 4, -2, 9, -5, 1, 1, -2, -5, -6, 4, 1, 0, -5, -5, -3, 0, -3, -2, 3, -5, -2, -7, -4, 1, 7, 2, 5, 2, 2, 1, -6, 4, -8, -3, 0, -1, 4, -2, -7, -10, -8, 4, -6, -7, 0, 4, 2, 0, 1, 1, -6, -4, 1, -4, -4, 3, 1, 2, -6, 6, -1, 2, 5, -1, 3, -4, 2, 3, 0, -6, 4, 3, 4, 1, -4, 1]
    s1 := #[-1, 2, -2, 0, 0, -2, 0, 2, 0, 1, -2, 2, 1, 0, 0, -1, 0, 0, 0, -2, 2, 2, -2, 0, 0, 0, -1, 0, 0, 1, 2, -2, 1, 0, 2, 0, -2, 0, 0, -2, 2, -1]
    s2 := #[0, 0, 0, 0, 0, 0]
    expected := [0, 245, 0, 0, 7] }
theorem bfCert_234446a1_p7_valid : bfCert_234446a1_p7.isValid = true := by decide

def bfCert_19047851a1_p5 : BirchFrickeMTTCert :=
  { label := "19047851a1", r := 5, p := 5, nLvl := 3, ap := -3, scale := 2, alpha := 32
    s0 := #[4, 0, -1, -4, -1, -6, 5, 4, -4, 2, 0, 7, -7, -4, -3, -4, 3, 0, -2, -5, -4, -4, -5, -7, -3, 6, 1, 3, -3, -7, 4, -2, 2, -5, 0, 7, 1, 5, 7, 0, 5, 2, 4, 4, 4, 3, 0, 1, -1, -2, -2, -1, 1, 0, 3, 4, 4, 4, 2, 5, 0, 7, 5, 1, 7, 0, -5, 2, -2, 4, -7, -3, 3, 1, 6, -3, -7, -5, -4, -4, -5, -2, 0, 3, -4, -3, -4, -7, 7, 0, 2, -4, 4, 5, -6, -1, -4, -1, 0, 4]
    s1 := #[0, -1, -1, 1, -1, 0, 1, -1, 1, 1, 1, 1, -1, 1, 0, -1, 1, -1, -1, 0]
    s2 := #[0, 0, 0, 0]
    expected := [0, 25, 25, 50, 75, 40] }
theorem bfCert_19047851a1_p5_valid : bfCert_19047851a1_p5.isValid = true := by decide

theorem all_4_birch_fricke_mtt_derived_in_kernel :
    bfCert_24546a1_p5.isValid = true ∧ bfCert_24301a1_p5.isValid = true ∧
    bfCert_234446a1_p7.isValid = true ∧ bfCert_19047851a1_p5.isValid = true :=
  ⟨bfCert_24546a1_p5_valid, bfCert_24301a1_p5_valid, bfCert_234446a1_p7_valid, bfCert_19047851a1_p5_valid⟩

end BSDRank2
