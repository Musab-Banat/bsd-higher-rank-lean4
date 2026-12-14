/-!
# `BSDRank2CertsBase.lean` — Part 1 of Extended Zero-Axiom In-Kernel Certificates for `389a1`
Certifies all lookup tables + Manin/Hecke `T₂ = -2` relations, `supersing_p107_kernel_certified` (`p = 107`),
and chunks `0..7` of `kurihara_p7_kernel_certified` (`p = 7`).
-/

namespace BSD2Certs

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d < p + 1 → d ∣ p → d = 1 ∨ d = p

instance (p : Nat) : Decidable (IsPrime p) := by unfold IsPrime; infer_instance

theorem unique_multiple_in_hasse_window {d k L U N : Nat}
    (hdvd : d ∣ N) (hL : L ≤ N) (hU : N ≤ U)
    (hlo : k * d < L + d) (hhi : U < (k + 1) * d) :
    N = k * d := by
  obtain ⟨q, rfl⟩ := hdvd
  rw [Nat.mul_comm d q] at hL hU ⊢
  by_cases hqk : q < k
  · have h1 : (q + 1) * d ≤ k * d := Nat.mul_le_mul_right d (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  · by_cases hkq : k < q
    · have h2 : (k + 1) * d ≤ q * d := Nat.mul_le_mul_right d (by omega)
      omega
    · have : q = k := by omega
      rw [this]

def subMod (a b M : Nat) : Nat := (a + M - (b % M)) % M
def mulMod (a b M : Nat) : Nat := (a * b) % M
def sqrMod (a M : Nat) : Nat := (a * a) % M
def cubMod (a M : Nat) : Nat := mulMod (sqrMod a M) a M

def powModAux : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, acc => acc
  | fuel + 1, base, exp, M, acc =>
    if exp == 0 then acc
    else
      let acc' := if exp % 2 == 1 then mulMod acc base M else acc
      powModAux fuel (sqrMod base M) (exp / 2) M acc'

def intMod (x : Int) (M : Nat) : Nat :=
  let r := x % (M : Int)
  if r < 0 then (r + (M : Int)).toNat else r.toNat

def bitsBelowMSBAux : Nat → Nat → List Bool → List Bool
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    if n ≤ 1 then acc
    else bitsBelowMSBAux fuel (n / 2) ((n % 2 == 1) :: acc)

def bitsBelowMSB (m : Nat) : List Bool := bitsBelowMSBAux 16 m []

structure Tup8 where
  w0 : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat
  w4 : Nat
  w5 : Nat
  w6 : Nat
  w7 : Nat

def tupGet (w : Tup8) (idx : Nat) : Nat :=
  match idx with
  | 0 => w.w0 | 1 => w.w1 | 2 => w.w2 | 3 => w.w3
  | 4 => w.w4 | 5 => w.w5 | 6 => w.w6 | _ => w.w7

def oddAt (w : Tup8) (off M : Nat) : Nat :=
  let a := mulMod (tupGet w (off + 2)) (cubMod (tupGet w off) M) M
  let b := mulMod (tupGet w (off - 1)) (cubMod (tupGet w (off + 1)) M) M
  subMod a b M

def evenAt (w : Tup8) (off invP2 M : Nat) : Nat :=
  let t1 := mulMod (tupGet w (off + 2)) (sqrMod (tupGet w (off - 1)) M) M
  let t2 := mulMod (tupGet w (off - 2)) (sqrMod (tupGet w (off + 1)) M) M
  mulMod (mulMod (tupGet w off) (subMod t1 t2 M) M) invP2 M

def stepTup8 (w : Tup8) (bit : Bool) (invP2 M : Nat) : Tup8 :=
  if !bit then
    { w0 := oddAt w 1 M, w1 := evenAt w 2 invP2 M, w2 := oddAt w 2 M, w3 := evenAt w 3 invP2 M,
      w4 := oddAt w 3 M, w5 := evenAt w 4 invP2 M, w6 := oddAt w 4 M, w7 := evenAt w 5 invP2 M }
  else
    { w0 := evenAt w 2 invP2 M, w1 := oddAt w 2 M, w2 := evenAt w 3 invP2 M, w3 := oddAt w 3 M,
      w4 := evenAt w 4 invP2 M, w5 := oddAt w 4 M, w6 := evenAt w 5 invP2 M, w7 := oddAt w 5 M }

def psiModP389 (x0 y0 : Int) (p m : Nat) : Nat :=
  let b2 : Int := 4; let b4 : Int := -4; let b6 : Int := 1; let b8 : Int := -3
  let p2i : Int := 2 * y0 + 1
  let x2 := x0 * x0; let x3 := x2 * x0; let x4 := x2 * x2; let x5 := x4 * x0; let x6 := x3 * x3
  let p3i : Int := 3 * x4 + b2 * x3 + 3 * b4 * x2 + 3 * b6 * x0 + b8
  let p4i : Int := p2i * (2 * x6 + b2 * x5 + 5 * b4 * x4 + 10 * b6 * x3 + 10 * b8 * x2
                          + (b2 * b8 - b4 * b6) * x0 + (b4 * b8 - b6 * b6))
  let p2 := intMod p2i p
  let invP2 := powModAux 16 (p2 % p) (p - 2) p 1
  let p3 := intMod p3i p
  let p4 := intMod p4i p
  let p5 := subMod (mulMod p4 (cubMod p2 p) p) (cubMod p3 p) p
  let init : Tup8 := {
    w0 := subMod 0 p2 p, w1 := p - 1, w2 := 0, w3 := 1,
    w4 := p2, w5 := p3, w6 := p4, w7 := p5
  }
  ((bitsBelowMSB m).foldl (fun acc bit => stepTup8 acc bit invP2 p) init).w3

noncomputable section

def p1HalfAt (k : Nat) : Nat := (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec 2 (Bool.rec 2 4 (Nat.ble k 192)) (Nat.ble k 193)) (Bool.rec 4 (Bool.rec 3 4 (Nat.ble k 189)) (Nat.ble k 190)) (Nat.ble k 191)) (Bool.rec 2 (Bool.rec 1 (Bool.rec 1 2 (Nat.ble k 183)) (Nat.ble k 184)) (Nat.ble k 185)) (Nat.ble k 188)) (Bool.rec (Bool.rec (Bool.rec 1 2 (Nat.ble k 181)) (Bool.rec 1 0 (Nat.ble k 178)) (Nat.ble k 179)) (Bool.rec 1 (Bool.rec 1 (Bool.rec 1 0 (Nat.ble k 171)) (Nat.ble k 172)) (Nat.ble k 173)) (Nat.ble k 176)) (Nat.ble k 182)) (Bool.rec (Bool.rec (Bool.rec 1 (Bool.rec 0 (Bool.rec 2 0 (Nat.ble k 165)) (Nat.ble k 166)) (Nat.ble k 167)) (Bool.rec (Bool.rec 1 (Bool.rec 1 2 (Nat.ble k 162)) (Nat.ble k 163)) (Bool.rec 2 1 (Nat.ble k 160)) (Nat.ble k 161)) (Nat.ble k 164)) (Bool.rec (Bool.rec (Bool.rec 0 (Bool.rec 2 0 (Nat.ble k 156)) (Nat.ble k 157)) (Bool.rec 0 (Bool.rec 0 2 (Nat.ble k 153)) (Nat.ble k 154)) (Nat.ble k 155)) (Bool.rec 2 (Bool.rec 0 (Bool.rec 1 3 (Nat.ble k 147)) (Nat.ble k 148)) (Nat.ble k 149)) (Nat.ble k 152)) (Nat.ble k 158)) (Nat.ble k 170)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec 2 (Bool.rec 1 2 (Nat.ble k 144)) (Nat.ble k 145)) (Bool.rec 2 (Bool.rec 2 0 (Nat.ble k 141)) (Nat.ble k 142)) (Nat.ble k 143)) (Bool.rec 1 (Bool.rec 3 (Bool.rec 2 3 (Nat.ble k 135)) (Nat.ble k 136)) (Nat.ble k 137)) (Nat.ble k 140)) (Bool.rec (Bool.rec (Bool.rec 1 (Bool.rec 2 1 (Nat.ble k 132)) (Nat.ble k 133)) 2 (Nat.ble k 131)) (Bool.rec (Bool.rec 4 2 (Nat.ble k 127)) (Bool.rec 3 (Bool.rec 3 2 (Nat.ble k 123)) (Nat.ble k 124)) (Nat.ble k 125)) (Nat.ble k 128)) (Nat.ble k 134)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec 3 (Bool.rec 2 3 (Nat.ble k 120)) (Nat.ble k 121)) (Bool.rec 1 (Bool.rec 1 2 (Nat.ble k 117)) (Nat.ble k 118)) (Nat.ble k 119)) (Bool.rec (Bool.rec 1 (Bool.rec 2 1 (Nat.ble k 114)) (Nat.ble k 115)) 3 (Nat.ble k 113)) (Nat.ble k 116)) (Bool.rec 3 (Bool.rec (Bool.rec 2 (Bool.rec 1 3 (Nat.ble k 102)) (Nat.ble k 103)) (Bool.rec (Bool.rec 2 1 (Nat.ble k 100)) (Bool.rec 1 2 (Nat.ble k 98)) (Nat.ble k 99)) (Nat.ble k 101)) (Nat.ble k 104)) (Nat.ble k 110)) (Nat.ble k 122)) (Nat.ble k 146)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec 2 0 (Nat.ble k 96)) (Bool.rec 1 (Bool.rec 1 3 (Nat.ble k 92)) (Nat.ble k 93)) (Nat.ble k 94)) (Bool.rec (Bool.rec 4 3 (Nat.ble k 90)) (Bool.rec 2 (Bool.rec 2 4 (Nat.ble k 86)) (Nat.ble k 87)) (Nat.ble k 88)) (Nat.ble k 91)) (Bool.rec (Bool.rec (Bool.rec 3 2 (Nat.ble k 84)) (Bool.rec 3 (Bool.rec 3 4 (Nat.ble k 80)) (Nat.ble k 81)) (Nat.ble k 82)) (Bool.rec 4 (Bool.rec 2 (Bool.rec 2 3 (Nat.ble k 74)) (Nat.ble k 75)) (Nat.ble k 76)) (Nat.ble k 79)) (Nat.ble k 85)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec 3 (Bool.rec 3 2 (Nat.ble k 71)) (Nat.ble k 72)) 2 (Nat.ble k 70)) (Bool.rec (Bool.rec 2 (Bool.rec 1 2 (Nat.ble k 65)) (Nat.ble k 66)) (Bool.rec 0 2 (Nat.ble k 63)) (Nat.ble k 64)) (Nat.ble k 67)) (Bool.rec (Bool.rec (Bool.rec 2 (Bool.rec 2 4 (Nat.ble k 59)) (Nat.ble k 60)) 3 (Nat.ble k 58)) (Bool.rec (Bool.rec 3 2 (Nat.ble k 54)) 2 (Nat.ble k 52)) (Nat.ble k 55)) (Nat.ble k 61)) (Nat.ble k 73)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec 4 (Bool.rec 4 3 (Nat.ble k 46)) (Nat.ble k 47)) (Bool.rec 2 (Bool.rec 3 1 (Nat.ble k 43)) (Nat.ble k 44)) (Nat.ble k 45)) (Bool.rec (Bool.rec 3 (Bool.rec 2 1 (Nat.ble k 40)) (Nat.ble k 41)) (Bool.rec 2 (Bool.rec 3 2 (Nat.ble k 37)) (Nat.ble k 38)) (Nat.ble k 39)) (Nat.ble k 42)) (Bool.rec (Bool.rec (Bool.rec 2 3 (Nat.ble k 35)) (Bool.rec 4 (Bool.rec 4 3 (Nat.ble k 31)) (Nat.ble k 32)) (Nat.ble k 33)) (Bool.rec (Bool.rec 2 (Bool.rec 2 1 (Nat.ble k 28)) (Nat.ble k 29)) (Bool.rec 1 (Bool.rec 2 3 (Nat.ble k 25)) (Nat.ble k 26)) (Nat.ble k 27)) (Nat.ble k 30)) (Nat.ble k 36)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec 1 2 (Nat.ble k 23)) (Bool.rec 2 (Bool.rec 3 2 (Nat.ble k 19)) (Nat.ble k 20)) (Nat.ble k 21)) (Bool.rec (Bool.rec 1 (Bool.rec 2 1 (Nat.ble k 16)) (Nat.ble k 17)) (Bool.rec 2 (Bool.rec 3 2 (Nat.ble k 13)) (Nat.ble k 14)) (Nat.ble k 15)) (Nat.ble k 18)) (Bool.rec (Bool.rec (Bool.rec 2 (Bool.rec 1 2 (Nat.ble k 10)) (Nat.ble k 11)) (Bool.rec 3 (Bool.rec 2 1 (Nat.ble k 7)) (Nat.ble k 8)) (Nat.ble k 9)) (Bool.rec (Bool.rec 2 (Bool.rec 0 2 (Nat.ble k 4)) (Nat.ble k 5)) 2 (Nat.ble k 3)) (Nat.ble k 6)) (Nat.ble k 12)) (Nat.ble k 24)) (Nat.ble k 48)) (Nat.ble k 97))

def invHalfAt (k : Nat) : Nat := (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec 387 (Bool.rec 129 233 (Nat.ble k 192)) (Nat.ble k 193)) (Bool.rec 222 (Bool.rec 43 212 (Nat.ble k 189)) (Nat.ble k 190)) (Nat.ble k 191)) (Bool.rec (Bool.rec 329 (Bool.rec 337 366 (Nat.ble k 186)) (Nat.ble k 187)) (Bool.rec 307 (Bool.rec 74 372 (Nat.ble k 183)) (Nat.ble k 184)) (Nat.ble k 185)) (Nat.ble k 188)) (Bool.rec (Bool.rec (Bool.rec 280 (Bool.rec 144 67 (Nat.ble k 180)) (Nat.ble k 181)) (Bool.rec 276 (Bool.rec 330 200 (Nat.ble k 177)) (Nat.ble k 178)) (Nat.ble k 179)) (Bool.rec (Bool.rec 42 (Bool.rec 369 351 (Nat.ble k 174)) (Nat.ble k 175)) (Bool.rec 9 (Bool.rec 242 91 (Nat.ble k 171)) (Nat.ble k 172)) (Nat.ble k 173)) (Nat.ble k 176)) (Nat.ble k 182)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec 254 (Bool.rec 122 44 (Nat.ble k 168)) (Nat.ble k 169)) (Bool.rec 198 (Bool.rec 232 356 (Nat.ble k 165)) (Nat.ble k 166)) (Nat.ble k 167)) (Bool.rec (Bool.rec 102 (Bool.rec 284 377 (Nat.ble k 162)) (Nat.ble k 163)) (Bool.rec 29 (Bool.rec 124 252 (Nat.ble k 159)) (Nat.ble k 160)) (Nat.ble k 161)) (Nat.ble k 164)) (Bool.rec (Bool.rec (Bool.rec 357 (Bool.rec 223 197 (Nat.ble k 156)) (Nat.ble k 157)) (Bool.rec 128 (Bool.rec 48 239 (Nat.ble k 153)) (Nat.ble k 154)) (Nat.ble k 155)) (Bool.rec (Bool.rec 151 (Bool.rec 152 236 (Nat.ble k 150)) (Nat.ble k 151)) (Bool.rec 47 (Bool.rec 92 217 (Nat.ble k 147)) (Nat.ble k 148)) (Nat.ble k 149)) (Nat.ble k 152)) (Nat.ble k 158)) (Nat.ble k 170)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec 8 (Bool.rec 110 181 (Nat.ble k 144)) (Nat.ble k 145)) (Bool.rec 321 (Bool.rec 326 309 (Nat.ble k 141)) (Nat.ble k 142)) (Nat.ble k 143)) (Bool.rec (Bool.rec 364 (Bool.rec 14 358 (Nat.ble k 138)) (Nat.ble k 139)) (Bool.rec 230 (Bool.rec 123 219 (Nat.ble k 135)) (Nat.ble k 136)) (Nat.ble k 137)) (Nat.ble k 140)) (Bool.rec (Bool.rec (Bool.rec 90 (Bool.rec 117 56 (Nat.ble k 132)) (Nat.ble k 133)) (Bool.rec 98 (Bool.rec 3 193 (Nat.ble k 129)) (Nat.ble k 130)) (Nat.ble k 131)) (Bool.rec (Bool.rec 155 (Bool.rec 340 318 (Nat.ble k 126)) (Nat.ble k 127)) (Bool.rec 361 (Bool.rec 160 136 (Nat.ble k 123)) (Nat.ble k 124)) (Nat.ble k 125)) (Nat.ble k 128)) (Nat.ble k 134)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec 169 (Bool.rec 344 295 (Nat.ble k 120)) (Nat.ble k 121)) (Bool.rec 85 (Bool.rec 300 133 (Nat.ble k 117)) (Nat.ble k 118)) (Nat.ble k 119)) (Bool.rec (Bool.rec 332 (Bool.rec 274 331 (Nat.ble k 114)) (Nat.ble k 115)) (Bool.rec 210 (Bool.rec 66 382 (Nat.ble k 111)) (Nat.ble k 112)) (Nat.ble k 113)) (Nat.ble k 116)) (Bool.rec (Bool.rec (Bool.rec 145 (Bool.rec 207 371 (Nat.ble k 108)) (Nat.ble k 109)) (Bool.rec 40 (Bool.rec 378 226 (Nat.ble k 105)) (Nat.ble k 106)) (Nat.ble k 107)) (Bool.rec (Bool.rec 101 (Bool.rec 34 164 (Nat.ble k 102)) (Nat.ble k 103)) (Bool.rec (Bool.rec 104 354 (Nat.ble k 100)) (Bool.rec 334 131 (Nat.ble k 98)) (Nat.ble k 99)) (Nat.ble k 101)) (Nat.ble k 104)) (Nat.ble k 110)) (Nat.ble k 122)) (Nat.ble k 146)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec 385 (Bool.rec 77 86 (Nat.ble k 95)) (Nat.ble k 96)) (Bool.rec 269 (Bool.rec 343 148 (Nat.ble k 92)) (Nat.ble k 93)) (Nat.ble k 94)) (Bool.rec (Bool.rec 171 (Bool.rec 134 271 (Nat.ble k 89)) (Nat.ble k 90)) (Bool.rec 84 (Bool.rec 313 95 (Nat.ble k 86)) (Nat.ble k 87)) (Nat.ble k 88)) (Nat.ble k 91)) (Bool.rec (Bool.rec (Bool.rec 119 (Bool.rec 88 75 (Nat.ble k 83)) (Nat.ble k 84)) (Bool.rec 204 (Bool.rec 365 248 (Nat.ble k 80)) (Nat.ble k 81)) (Nat.ble k 82)) (Bool.rec (Bool.rec 325 (Bool.rec 5 96 (Nat.ble k 77)) (Nat.ble k 78)) (Bool.rec 302 (Bool.rec 83 184 (Nat.ble k 74)) (Nat.ble k 75)) (Nat.ble k 76)) (Nat.ble k 79)) (Nat.ble k 85)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec 16 (Bool.rec 362 263 (Nat.ble k 71)) (Nat.ble k 72)) (Bool.rec 339 (Bool.rec 327 246 (Nat.ble k 68)) (Nat.ble k 69)) (Nat.ble k 70)) (Bool.rec (Bool.rec 180 (Bool.rec 112 6 (Nat.ble k 65)) (Nat.ble k 66)) (Bool.rec 310 (Bool.rec 247 320 (Nat.ble k 62)) (Nat.ble k 63)) (Nat.ble k 64)) (Nat.ble k 67)) (Bool.rec (Bool.rec (Bool.rec 338 (Bool.rec 201 211 (Nat.ble k 59)) (Nat.ble k 60)) (Bool.rec 275 (Bool.rec 273 132 (Nat.ble k 56)) (Nat.ble k 57)) (Nat.ble k 58)) (Bool.rec (Bool.rec 290 (Bool.rec 353 367 (Nat.ble k 53)) (Nat.ble k 54)) (Bool.rec (Bool.rec 202 328 (Nat.ble k 51)) (Bool.rec 319 262 (Nat.ble k 49)) (Nat.ble k 50)) (Nat.ble k 52)) (Nat.ble k 55)) (Nat.ble k 61)) (Nat.ble k 73)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec 154 (Bool.rec 149 296 (Nat.ble k 46)) (Nat.ble k 47)) (Bool.rec 268 (Bool.rec 168 190 (Nat.ble k 43)) (Nat.ble k 44)) (Nat.ble k 45)) (Bool.rec (Bool.rec 176 (Bool.rec 19 107 (Nat.ble k 40)) (Nat.ble k 41)) (Bool.rec 10 (Bool.rec 215 368 (Nat.ble k 37)) (Nat.ble k 38)) (Nat.ble k 39)) (Nat.ble k 42)) (Bool.rec (Bool.rec (Bool.rec 335 (Bool.rec 289 103 (Nat.ble k 34)) (Nat.ble k 35)) (Bool.rec 224 (Bool.rec 231 251 (Nat.ble k 31)) (Nat.ble k 32)) (Nat.ble k 33)) (Bool.rec (Bool.rec 13 (Bool.rec 161 264 (Nat.ble k 28)) (Nat.ble k 29)) (Bool.rec 317 (Bool.rec 15 249 (Nat.ble k 25)) (Nat.ble k 26)) (Nat.ble k 27)) (Nat.ble k 30)) (Nat.ble k 36)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec 308 (Bool.rec 203 336 (Nat.ble k 22)) (Nat.ble k 23)) (Bool.rec 352 (Bool.rec 214 41 (Nat.ble k 19)) (Nat.ble k 20)) (Nat.ble k 21)) (Bool.rec (Bool.rec 281 (Bool.rec 206 73 (Nat.ble k 16)) (Nat.ble k 17)) (Bool.rec 26 (Bool.rec 139 30 (Nat.ble k 13)) (Nat.ble k 14)) (Nat.ble k 15)) (Nat.ble k 18)) (Bool.rec (Bool.rec (Bool.rec 227 (Bool.rec 283 39 (Nat.ble k 10)) (Nat.ble k 11)) (Bool.rec 173 (Bool.rec 146 278 (Nat.ble k 7)) (Nat.ble k 8)) (Nat.ble k 9)) (Bool.rec (Bool.rec 65 (Bool.rec 78 292 (Nat.ble k 4)) (Nat.ble k 5)) (Bool.rec (Bool.rec 130 195 (Nat.ble k 2)) (Bool.rec 1 0 (Nat.ble k 0)) (Nat.ble k 1)) (Nat.ble k 3)) (Nat.ble k 6)) (Nat.ble k 12)) (Nat.ble k 24)) (Nat.ble k 48)) (Nat.ble k 97))

def teich107At (k : Nat) : Nat := (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec 695 (Bool.rec 9254 6364 (Nat.ble k 51)) (Nat.ble k 52)) (Bool.rec 11285 (Bool.rec 3473 3365 (Nat.ble k 48)) (Nat.ble k 49)) (Nat.ble k 50)) (Bool.rec (Bool.rec 5932 (Bool.rec 9141 10210 (Nat.ble k 45)) (Nat.ble k 46)) (Bool.rec (Bool.rec 7855 3895 (Nat.ble k 43)) (Bool.rec 9672 469 (Nat.ble k 41)) (Nat.ble k 42)) (Nat.ble k 44)) (Nat.ble k 47)) (Bool.rec (Bool.rec (Bool.rec 6246 (Bool.rec 3998 5602 (Nat.ble k 38)) (Nat.ble k 39)) (Bool.rec (Bool.rec 8811 7954 (Nat.ble k 36)) (Bool.rec 9879 7952 (Nat.ble k 34)) (Nat.ble k 35)) (Nat.ble k 37)) (Bool.rec (Bool.rec 5383 (Bool.rec 5061 9019 (Nat.ble k 31)) (Nat.ble k 32)) (Bool.rec (Bool.rec 1100 9445 (Nat.ble k 29)) (Bool.rec 3666 2167 (Nat.ble k 27)) (Nat.ble k 28)) (Nat.ble k 30)) (Nat.ble k 33)) (Nat.ble k 40)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec 2808 (Bool.rec 10939 8370 (Nat.ble k 24)) (Nat.ble k 25)) (Bool.rec 1200 (Bool.rec 1948 9972 (Nat.ble k 21)) (Nat.ble k 22)) (Nat.ble k 23)) (Bool.rec (Bool.rec 9650 (Bool.rec 10719 1837 (Nat.ble k 18)) (Nat.ble k 19)) (Bool.rec (Bool.rec 3227 8897 (Nat.ble k 16)) (Bool.rec 2583 5257 (Nat.ble k 14)) (Nat.ble k 15)) (Nat.ble k 17)) (Nat.ble k 20)) (Bool.rec (Bool.rec (Bool.rec 6219 (Bool.rec 10391 8571 (Nat.ble k 11)) (Nat.ble k 12)) (Bool.rec (Bool.rec 2364 5573 (Nat.ble k 9)) (Bool.rec 10494 10065 (Nat.ble k 7)) (Nat.ble k 8)) (Nat.ble k 10)) (Bool.rec (Bool.rec 2574 (Bool.rec 5676 11132 (Nat.ble k 4)) (Nat.ble k 5)) (Bool.rec (Bool.rec 8563 2784 (Nat.ble k 2)) (Bool.rec 1 0 (Nat.ble k 0)) (Nat.ble k 1)) (Nat.ble k 3)) (Nat.ble k 6)) (Nat.ble k 13)) (Nat.ble k 26))

def dl113At (k : Nat) : Nat := (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec 0 (Bool.rec 5 1 (Nat.ble k 110)) (Nat.ble k 111)) (Bool.rec (Bool.rec 3 6 (Nat.ble k 108)) (Bool.rec 6 1 (Nat.ble k 106)) (Nat.ble k 107)) (Nat.ble k 109)) (Bool.rec (Bool.rec 1 (Bool.rec 2 4 (Nat.ble k 103)) (Nat.ble k 104)) (Bool.rec 4 (Bool.rec 1 6 (Nat.ble k 99)) (Nat.ble k 100)) (Nat.ble k 102)) (Nat.ble k 105)) (Bool.rec (Bool.rec (Bool.rec 0 (Bool.rec 6 5 (Nat.ble k 96)) (Nat.ble k 97)) (Bool.rec (Bool.rec 0 1 (Nat.ble k 94)) 2 (Nat.ble k 93)) (Nat.ble k 95)) (Bool.rec (Bool.rec 2 (Bool.rec 6 2 (Nat.ble k 89)) (Nat.ble k 90)) (Bool.rec (Bool.rec 5 6 (Nat.ble k 87)) (Bool.rec 3 4 (Nat.ble k 85)) (Nat.ble k 86)) (Nat.ble k 88)) (Nat.ble k 91)) (Nat.ble k 98)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec 5 (Bool.rec 5 1 (Nat.ble k 82)) (Nat.ble k 83)) (Bool.rec (Bool.rec 4 5 (Nat.ble k 80)) (Bool.rec 3 0 (Nat.ble k 78)) (Nat.ble k 79)) (Nat.ble k 81)) (Bool.rec (Bool.rec 5 (Bool.rec 4 6 (Nat.ble k 75)) (Nat.ble k 76)) (Bool.rec (Bool.rec 2 0 (Nat.ble k 73)) (Bool.rec 3 0 (Nat.ble k 71)) (Nat.ble k 72)) (Nat.ble k 74)) (Nat.ble k 77)) (Bool.rec (Bool.rec (Bool.rec 5 (Bool.rec 0 1 (Nat.ble k 68)) (Nat.ble k 69)) (Bool.rec (Bool.rec 4 3 (Nat.ble k 66)) (Bool.rec 0 2 (Nat.ble k 64)) (Nat.ble k 65)) (Nat.ble k 67)) (Bool.rec (Bool.rec 3 (Bool.rec 6 4 (Nat.ble k 61)) (Nat.ble k 62)) (Bool.rec (Bool.rec 3 1 (Nat.ble k 59)) (Bool.rec 3 2 (Nat.ble k 57)) (Nat.ble k 58)) (Nat.ble k 60)) (Nat.ble k 63)) (Nat.ble k 70)) (Nat.ble k 84)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec 2 (Bool.rec 3 1 (Nat.ble k 54)) (Nat.ble k 55)) (Bool.rec (Bool.rec 3 4 (Nat.ble k 52)) (Bool.rec 6 3 (Nat.ble k 50)) (Nat.ble k 51)) (Nat.ble k 53)) (Bool.rec (Bool.rec 2 (Bool.rec 0 3 (Nat.ble k 47)) (Nat.ble k 48)) (Bool.rec (Bool.rec 4 1 (Nat.ble k 45)) (Bool.rec 0 5 (Nat.ble k 43)) (Nat.ble k 44)) (Nat.ble k 46)) (Nat.ble k 49)) (Bool.rec (Bool.rec (Bool.rec 0 (Bool.rec 3 0 (Nat.ble k 40)) (Nat.ble k 41)) (Bool.rec (Bool.rec 2 6 (Nat.ble k 38)) (Bool.rec 4 5 (Nat.ble k 36)) (Nat.ble k 37)) (Nat.ble k 39)) (Bool.rec (Bool.rec 0 (Bool.rec 3 5 (Nat.ble k 33)) (Nat.ble k 34)) (Bool.rec (Bool.rec 4 1 (Nat.ble k 31)) 5 (Nat.ble k 30)) (Nat.ble k 32)) (Nat.ble k 35)) (Nat.ble k 42)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec 4 (Bool.rec 3 6 (Nat.ble k 26)) (Nat.ble k 27)) (Bool.rec (Bool.rec 5 2 (Nat.ble k 24)) (Bool.rec 6 2 (Nat.ble k 22)) (Nat.ble k 23)) (Nat.ble k 25)) (Bool.rec (Bool.rec 2 (Bool.rec 2 1 (Nat.ble k 19)) (Nat.ble k 20)) (Bool.rec (Bool.rec 0 5 (Nat.ble k 17)) (Bool.rec 6 0 (Nat.ble k 15)) (Nat.ble k 16)) (Nat.ble k 18)) (Nat.ble k 21)) (Bool.rec (Bool.rec (Bool.rec 6 (Bool.rec 1 4 (Nat.ble k 12)) (Nat.ble k 13)) (Bool.rec 4 (Bool.rec 2 1 (Nat.ble k 8)) (Nat.ble k 9)) (Nat.ble k 11)) (Bool.rec (Bool.rec (Bool.rec 1 6 (Nat.ble k 6)) (Bool.rec 6 3 (Nat.ble k 4)) (Nat.ble k 5)) (Bool.rec (Bool.rec 1 5 (Nat.ble k 2)) 0 (Nat.ble k 1)) (Nat.ble k 3)) (Nat.ble k 7)) (Nat.ble k 14)) (Nat.ble k 28)) (Nat.ble k 56))

def dl673At (k : Nat) : Nat := (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec 0 (Bool.rec 4 (Bool.rec 0 1 (Nat.ble k 668)) (Nat.ble k 669)) (Nat.ble k 670)) (Bool.rec (Bool.rec 4 3 (Nat.ble k 666)) (Bool.rec 0 1 (Nat.ble k 664)) (Nat.ble k 665)) (Nat.ble k 667)) (Bool.rec (Bool.rec 4 (Bool.rec 2 (Bool.rec 3 5 (Nat.ble k 658)) (Nat.ble k 659)) (Nat.ble k 660)) (Bool.rec (Bool.rec 0 (Bool.rec 2 1 (Nat.ble k 655)) (Nat.ble k 656)) (Bool.rec 3 (Bool.rec 1 0 (Nat.ble k 652)) (Nat.ble k 653)) (Nat.ble k 654)) (Nat.ble k 657)) (Nat.ble k 662)) (Bool.rec (Bool.rec (Bool.rec 4 (Bool.rec 4 2 (Nat.ble k 648)) (Nat.ble k 649)) (Bool.rec (Bool.rec 5 3 (Nat.ble k 645)) (Bool.rec 0 (Bool.rec 5 4 (Nat.ble k 642)) (Nat.ble k 643)) (Nat.ble k 644)) (Nat.ble k 646)) (Bool.rec (Bool.rec (Bool.rec 0 1 (Nat.ble k 640)) (Bool.rec 2 (Bool.rec 4 1 (Nat.ble k 637)) (Nat.ble k 638)) (Nat.ble k 639)) (Bool.rec (Bool.rec 2 (Bool.rec 3 6 (Nat.ble k 634)) (Nat.ble k 635)) (Bool.rec 1 (Bool.rec 2 0 (Nat.ble k 631)) (Nat.ble k 632)) (Nat.ble k 633)) (Nat.ble k 636)) (Nat.ble k 641)) (Nat.ble k 651)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec 5 4 (Nat.ble k 629)) (Bool.rec 2 (Bool.rec 4 2 (Nat.ble k 626)) (Nat.ble k 627)) (Nat.ble k 628)) (Bool.rec (Bool.rec 4 6 (Nat.ble k 624)) (Bool.rec 2 (Bool.rec 6 2 (Nat.ble k 621)) (Nat.ble k 622)) (Nat.ble k 623)) (Nat.ble k 625)) (Bool.rec (Bool.rec 5 (Bool.rec 5 (Bool.rec 3 0 (Nat.ble k 616)) (Nat.ble k 617)) (Nat.ble k 618)) (Bool.rec (Bool.rec 0 (Bool.rec 0 5 (Nat.ble k 613)) (Nat.ble k 614)) (Bool.rec 3 4 (Nat.ble k 611)) (Nat.ble k 612)) (Nat.ble k 615)) (Nat.ble k 620)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec 0 3 (Nat.ble k 608)) (Bool.rec 1 (Bool.rec 3 2 (Nat.ble k 605)) (Nat.ble k 606)) (Nat.ble k 607)) (Bool.rec (Bool.rec 1 4 (Nat.ble k 603)) (Bool.rec 1 (Bool.rec 1 6 (Nat.ble k 600)) (Nat.ble k 601)) (Nat.ble k 602)) (Nat.ble k 604)) (Bool.rec (Bool.rec (Bool.rec 2 6 (Nat.ble k 598)) (Bool.rec 3 (Bool.rec 0 6 (Nat.ble k 595)) (Nat.ble k 596)) (Nat.ble k 597)) (Bool.rec (Bool.rec 2 (Bool.rec 1 2 (Nat.ble k 592)) (Nat.ble k 593)) (Bool.rec 2 (Bool.rec 1 0 (Nat.ble k 589)) (Nat.ble k 590)) (Nat.ble k 591)) (Nat.ble k 594)) (Nat.ble k 599)) (Nat.ble k 609)) (Nat.ble k 630)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec 3 5 (Nat.ble k 587)) (Bool.rec 4 (Bool.rec 4 6 (Nat.ble k 584)) (Nat.ble k 585)) (Nat.ble k 586)) (Bool.rec (Bool.rec 2 5 (Nat.ble k 582)) (Bool.rec 4 (Bool.rec 1 2 (Nat.ble k 579)) (Nat.ble k 580)) (Nat.ble k 581)) (Nat.ble k 583)) (Bool.rec (Bool.rec 4 (Bool.rec 1 (Bool.rec 6 5 (Nat.ble k 574)) (Nat.ble k 575)) (Nat.ble k 576)) (Bool.rec (Bool.rec 2 6 (Nat.ble k 572)) (Bool.rec 1 (Bool.rec 2 1 (Nat.ble k 568)) (Nat.ble k 569)) (Nat.ble k 570)) (Nat.ble k 573)) (Nat.ble k 578)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec 5 0 (Nat.ble k 566)) (Bool.rec 5 (Bool.rec 6 5 (Nat.ble k 563)) (Nat.ble k 564)) (Nat.ble k 565)) (Bool.rec (Bool.rec 6 3 (Nat.ble k 561)) (Bool.rec 4 (Bool.rec 0 5 (Nat.ble k 558)) (Nat.ble k 559)) (Nat.ble k 560)) (Nat.ble k 562)) (Bool.rec (Bool.rec (Bool.rec 0 3 (Nat.ble k 556)) (Bool.rec 0 5 (Nat.ble k 554)) (Nat.ble k 555)) (Bool.rec (Bool.rec 1 (Bool.rec 3 6 (Nat.ble k 550)) (Nat.ble k 551)) (Bool.rec 4 (Bool.rec 3 4 (Nat.ble k 547)) (Nat.ble k 548)) (Nat.ble k 549)) (Nat.ble k 552)) (Nat.ble k 557)) (Nat.ble k 567)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec 2 0 (Nat.ble k 545)) (Bool.rec 2 (Bool.rec 3 0 (Nat.ble k 542)) (Nat.ble k 543)) (Nat.ble k 544)) (Bool.rec (Bool.rec 1 6 (Nat.ble k 540)) (Bool.rec 3 (Bool.rec 6 2 (Nat.ble k 537)) (Nat.ble k 538)) (Nat.ble k 539)) (Nat.ble k 541)) (Bool.rec (Bool.rec (Bool.rec 3 1 (Nat.ble k 535)) (Bool.rec 3 (Bool.rec 4 6 (Nat.ble k 532)) (Nat.ble k 533)) (Nat.ble k 534)) (Bool.rec (Bool.rec 1 (Bool.rec 6 1 (Nat.ble k 529)) (Nat.ble k 530)) (Bool.rec 1 (Bool.rec 6 3 (Nat.ble k 526)) (Nat.ble k 527)) (Nat.ble k 528)) (Nat.ble k 531)) (Nat.ble k 536)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec 2 0 (Nat.ble k 524)) (Bool.rec 6 (Bool.rec 1 3 (Nat.ble k 521)) (Nat.ble k 522)) (Nat.ble k 523)) (Bool.rec (Bool.rec 3 0 (Nat.ble k 519)) (Bool.rec 5 (Bool.rec 6 2 (Nat.ble k 516)) (Nat.ble k 517)) (Nat.ble k 518)) (Nat.ble k 520)) (Bool.rec (Bool.rec 2 (Bool.rec 1 (Bool.rec 0 2 (Nat.ble k 511)) (Nat.ble k 512)) (Nat.ble k 513)) (Bool.rec (Bool.rec 0 2 (Nat.ble k 509)) (Bool.rec 1 (Bool.rec 1 0 (Nat.ble k 505)) (Nat.ble k 506)) (Nat.ble k 507)) (Nat.ble k 510)) (Nat.ble k 515)) (Nat.ble k 525)) (Nat.ble k 546)) (Nat.ble k 588)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec 4 3 (Nat.ble k 503)) (Bool.rec 4 (Bool.rec 5 3 (Nat.ble k 500)) (Nat.ble k 501)) (Nat.ble k 502)) (Bool.rec (Bool.rec 4 5 (Nat.ble k 498)) (Bool.rec 4 (Bool.rec 4 6 (Nat.ble k 495)) (Nat.ble k 496)) (Nat.ble k 497)) (Nat.ble k 499)) (Bool.rec (Bool.rec (Bool.rec 5 2 (Nat.ble k 493)) (Bool.rec 6 (Bool.rec 5 0 (Nat.ble k 490)) (Nat.ble k 491)) (Nat.ble k 492)) (Bool.rec (Bool.rec 4 (Bool.rec 3 1 (Nat.ble k 487)) (Nat.ble k 488)) (Bool.rec 6 (Bool.rec 2 1 (Nat.ble k 484)) (Nat.ble k 485)) (Nat.ble k 486)) (Nat.ble k 489)) (Nat.ble k 494)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec 4 5 (Nat.ble k 482)) (Bool.rec 4 (Bool.rec 5 1 (Nat.ble k 479)) (Nat.ble k 480)) (Nat.ble k 481)) (Bool.rec (Bool.rec 0 6 (Nat.ble k 477)) (Bool.rec 5 (Bool.rec 5 6 (Nat.ble k 474)) (Nat.ble k 475)) (Nat.ble k 476)) (Nat.ble k 478)) (Bool.rec (Bool.rec (Bool.rec 2 0 (Nat.ble k 472)) (Bool.rec 6 (Bool.rec 3 6 (Nat.ble k 469)) (Nat.ble k 470)) (Nat.ble k 471)) (Bool.rec (Bool.rec 3 (Bool.rec 1 5 (Nat.ble k 466)) (Nat.ble k 467)) (Bool.rec 2 (Bool.rec 0 1 (Nat.ble k 463)) (Nat.ble k 464)) (Nat.ble k 465)) (Nat.ble k 468)) (Nat.ble k 473)) (Nat.ble k 483)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec 4 5 (Nat.ble k 461)) (Bool.rec 5 (Bool.rec 0 6 (Nat.ble k 458)) (Nat.ble k 459)) (Nat.ble k 460)) (Bool.rec (Bool.rec 5 0 (Nat.ble k 456)) (Bool.rec 6 (Bool.rec 3 5 (Nat.ble k 453)) (Nat.ble k 454)) (Nat.ble k 455)) (Nat.ble k 457)) (Bool.rec (Bool.rec (Bool.rec 4 6 (Nat.ble k 451)) 3 (Nat.ble k 450)) (Bool.rec (Bool.rec 4 (Bool.rec 3 0 (Nat.ble k 445)) (Nat.ble k 446)) (Bool.rec 6 (Bool.rec 5 4 (Nat.ble k 442)) (Nat.ble k 443)) (Nat.ble k 444)) (Nat.ble k 447)) (Nat.ble k 452)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec 0 5 (Nat.ble k 440)) (Bool.rec 3 (Bool.rec 3 0 (Nat.ble k 437)) (Nat.ble k 438)) (Nat.ble k 439)) (Bool.rec (Bool.rec 6 5 (Nat.ble k 435)) (Bool.rec 0 5 (Nat.ble k 433)) (Nat.ble k 434)) (Nat.ble k 436)) (Bool.rec (Bool.rec (Bool.rec 1 6 (Nat.ble k 430)) (Bool.rec 3 (Bool.rec 0 6 (Nat.ble k 427)) (Nat.ble k 428)) (Nat.ble k 429)) (Bool.rec (Bool.rec 5 (Bool.rec 4 5 (Nat.ble k 424)) (Nat.ble k 425)) (Bool.rec 3 4 (Nat.ble k 422)) (Nat.ble k 423)) (Nat.ble k 426)) (Nat.ble k 431)) (Nat.ble k 441)) (Nat.ble k 462)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec 1 2 (Nat.ble k 419)) (Bool.rec 0 (Bool.rec 0 2 (Nat.ble k 416)) (Nat.ble k 417)) (Nat.ble k 418)) (Bool.rec (Bool.rec 2 5 (Nat.ble k 414)) (Bool.rec 3 (Bool.rec 1 0 (Nat.ble k 411)) (Nat.ble k 412)) (Nat.ble k 413)) (Nat.ble k 415)) (Bool.rec (Bool.rec (Bool.rec 3 1 (Nat.ble k 409)) (Bool.rec 6 (Bool.rec 6 3 (Nat.ble k 406)) (Nat.ble k 407)) (Nat.ble k 408)) (Bool.rec (Bool.rec 3 6 (Nat.ble k 404)) (Bool.rec 0 2 (Nat.ble k 401)) (Nat.ble k 402)) (Nat.ble k 405)) (Nat.ble k 410)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec 3 6 (Nat.ble k 398)) (Bool.rec 1 (Bool.rec 5 3 (Nat.ble k 395)) (Nat.ble k 396)) (Nat.ble k 397)) (Bool.rec (Bool.rec 5 4 (Nat.ble k 393)) (Bool.rec 6 (Bool.rec 6 0 (Nat.ble k 390)) (Nat.ble k 391)) (Nat.ble k 392)) (Nat.ble k 394)) (Bool.rec (Bool.rec 1 (Bool.rec 6 (Bool.rec 5 1 (Nat.ble k 385)) (Nat.ble k 386)) (Nat.ble k 387)) (Bool.rec (Bool.rec 4 (Bool.rec 1 5 (Nat.ble k 382)) (Nat.ble k 383)) (Bool.rec 6 (Bool.rec 4 3 (Nat.ble k 379)) (Nat.ble k 380)) (Nat.ble k 381)) (Nat.ble k 384)) (Nat.ble k 389)) (Nat.ble k 399)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec 1 2 (Nat.ble k 377)) (Bool.rec 2 (Bool.rec 0 6 (Nat.ble k 374)) (Nat.ble k 375)) (Nat.ble k 376)) (Bool.rec (Bool.rec 6 1 (Nat.ble k 372)) (Bool.rec 1 3 (Nat.ble k 370)) (Nat.ble k 371)) (Nat.ble k 373)) (Bool.rec (Bool.rec (Bool.rec 4 3 (Nat.ble k 367)) (Bool.rec 0 (Bool.rec 0 5 (Nat.ble k 364)) (Nat.ble k 365)) (Nat.ble k 366)) (Bool.rec (Bool.rec 5 6 (Nat.ble k 362)) (Bool.rec 2 (Bool.rec 2 5 (Nat.ble k 358)) (Nat.ble k 359)) (Nat.ble k 360)) (Nat.ble k 363)) (Nat.ble k 368)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec 2 6 (Nat.ble k 356)) (Bool.rec 2 (Bool.rec 4 1 (Nat.ble k 353)) (Nat.ble k 354)) (Nat.ble k 355)) (Bool.rec (Bool.rec 4 0 (Nat.ble k 351)) (Bool.rec 5 (Bool.rec 2 4 (Nat.ble k 348)) (Nat.ble k 349)) (Nat.ble k 350)) (Nat.ble k 352)) (Bool.rec (Bool.rec (Bool.rec 0 3 (Nat.ble k 346)) (Bool.rec 2 (Bool.rec 5 2 (Nat.ble k 343)) (Nat.ble k 344)) (Nat.ble k 345)) (Bool.rec (Bool.rec 4 (Bool.rec 1 3 (Nat.ble k 340)) (Nat.ble k 341)) (Bool.rec 1 (Bool.rec 4 0 (Nat.ble k 337)) (Nat.ble k 338)) (Nat.ble k 339)) (Nat.ble k 342)) (Nat.ble k 347)) (Nat.ble k 357)) (Nat.ble k 378)) (Nat.ble k 420)) (Nat.ble k 504)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec 0 4 (Nat.ble k 335)) (Bool.rec 1 (Bool.rec 3 1 (Nat.ble k 332)) (Nat.ble k 333)) (Nat.ble k 334)) (Bool.rec (Bool.rec 4 2 (Nat.ble k 330)) (Bool.rec 5 (Bool.rec 2 3 (Nat.ble k 327)) (Nat.ble k 328)) (Nat.ble k 329)) (Nat.ble k 331)) (Bool.rec (Bool.rec (Bool.rec 0 4 (Nat.ble k 325)) (Bool.rec 2 (Bool.rec 5 0 (Nat.ble k 322)) (Nat.ble k 323)) (Nat.ble k 324)) (Bool.rec (Bool.rec 4 (Bool.rec 1 4 (Nat.ble k 319)) (Nat.ble k 320)) (Bool.rec 2 (Bool.rec 6 2 (Nat.ble k 316)) (Nat.ble k 317)) (Nat.ble k 318)) (Nat.ble k 321)) (Nat.ble k 326)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec 5 2 (Nat.ble k 314)) (Bool.rec 2 6 (Nat.ble k 312)) (Nat.ble k 313)) (Bool.rec 5 (Bool.rec 0 (Bool.rec 0 3 (Nat.ble k 306)) (Nat.ble k 307)) (Nat.ble k 308)) (Nat.ble k 310)) (Bool.rec (Bool.rec (Bool.rec 4 3 (Nat.ble k 304)) (Bool.rec 3 1 (Nat.ble k 302)) (Nat.ble k 303)) (Bool.rec (Bool.rec 6 (Bool.rec 6 0 (Nat.ble k 298)) (Nat.ble k 299)) (Bool.rec 2 (Bool.rec 2 1 (Nat.ble k 295)) (Nat.ble k 296)) (Nat.ble k 297)) (Nat.ble k 300)) (Nat.ble k 305)) (Nat.ble k 315)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec 3 4 (Nat.ble k 293)) (Bool.rec 6 (Bool.rec 5 1 (Nat.ble k 290)) (Nat.ble k 291)) (Nat.ble k 292)) (Bool.rec (Bool.rec 4 1 (Nat.ble k 288)) (Bool.rec 5 (Bool.rec 6 1 (Nat.ble k 285)) (Nat.ble k 286)) (Nat.ble k 287)) (Nat.ble k 289)) (Bool.rec (Bool.rec (Bool.rec 1 0 (Nat.ble k 283)) (Bool.rec 6 (Bool.rec 6 4 (Nat.ble k 280)) (Nat.ble k 281)) (Nat.ble k 282)) (Bool.rec (Bool.rec 5 (Bool.rec 3 5 (Nat.ble k 277)) (Nat.ble k 278)) (Bool.rec 1 (Bool.rec 6 3 (Nat.ble k 274)) (Nat.ble k 275)) (Nat.ble k 276)) (Nat.ble k 279)) (Nat.ble k 284)) (Bool.rec (Bool.rec (Bool.rec 2 (Bool.rec 0 6 (Nat.ble k 270)) (Nat.ble k 271)) (Bool.rec 3 (Bool.rec 6 (Bool.rec 6 1 (Nat.ble k 264)) (Nat.ble k 265)) (Nat.ble k 266)) (Nat.ble k 268)) (Bool.rec (Bool.rec (Bool.rec 3 0 (Nat.ble k 262)) (Bool.rec 1 (Bool.rec 3 5 (Nat.ble k 259)) (Nat.ble k 260)) (Nat.ble k 261)) (Bool.rec (Bool.rec 2 (Bool.rec 2 0 (Nat.ble k 256)) (Nat.ble k 257)) (Bool.rec 0 (Bool.rec 2 1 (Nat.ble k 253)) (Nat.ble k 254)) (Nat.ble k 255)) (Nat.ble k 258)) (Nat.ble k 263)) (Nat.ble k 273)) (Nat.ble k 294)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec 4 (Bool.rec 3 (Bool.rec 5 4 (Nat.ble k 248)) (Nat.ble k 249)) (Nat.ble k 250)) (Bool.rec (Bool.rec 5 6 (Nat.ble k 246)) (Bool.rec 0 (Bool.rec 3 6 (Nat.ble k 243)) (Nat.ble k 244)) (Nat.ble k 245)) (Nat.ble k 247)) (Bool.rec (Bool.rec (Bool.rec 1 5 (Nat.ble k 241)) (Bool.rec 5 (Bool.rec 0 5 (Nat.ble k 238)) (Nat.ble k 239)) (Nat.ble k 240)) (Bool.rec (Bool.rec 6 (Bool.rec 0 3 (Nat.ble k 235)) (Nat.ble k 236)) (Bool.rec 3 (Bool.rec 5 0 (Nat.ble k 232)) (Nat.ble k 233)) (Nat.ble k 234)) (Nat.ble k 237)) (Nat.ble k 242)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec 4 5 (Nat.ble k 230)) (Bool.rec 6 (Bool.rec 0 3 (Nat.ble k 227)) (Nat.ble k 228)) (Nat.ble k 229)) (Bool.rec (Bool.rec 4 3 (Nat.ble k 225)) (Bool.rec 3 (Bool.rec 3 6 (Nat.ble k 222)) (Nat.ble k 223)) (Nat.ble k 224)) (Nat.ble k 226)) (Bool.rec (Bool.rec (Bool.rec 4 5 (Nat.ble k 220)) (Bool.rec 3 (Bool.rec 6 0 (Nat.ble k 217)) (Nat.ble k 218)) (Nat.ble k 219)) (Bool.rec (Bool.rec 5 (Bool.rec 6 0 (Nat.ble k 214)) (Nat.ble k 215)) (Bool.rec 5 (Bool.rec 5 4 (Nat.ble k 211)) (Nat.ble k 212)) (Nat.ble k 213)) (Nat.ble k 216)) (Nat.ble k 221)) (Nat.ble k 231)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec 1 0 (Nat.ble k 209)) (Bool.rec 2 (Bool.rec 5 1 (Nat.ble k 206)) (Nat.ble k 207)) (Nat.ble k 208)) (Bool.rec (Bool.rec 3 6 (Nat.ble k 204)) (Bool.rec 3 (Bool.rec 6 0 (Nat.ble k 201)) (Nat.ble k 202)) (Nat.ble k 203)) (Nat.ble k 205)) (Bool.rec (Bool.rec (Bool.rec 2 6 (Nat.ble k 199)) (Bool.rec 5 (Bool.rec 5 6 (Nat.ble k 196)) (Nat.ble k 197)) (Nat.ble k 198)) (Bool.rec (Bool.rec 0 (Bool.rec 1 5 (Nat.ble k 193)) (Nat.ble k 194)) (Bool.rec 4 (Bool.rec 5 4 (Nat.ble k 190)) (Nat.ble k 191)) (Nat.ble k 192)) (Nat.ble k 195)) (Nat.ble k 200)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec 1 2 (Nat.ble k 188)) (Bool.rec 6 (Bool.rec 1 3 (Nat.ble k 185)) (Nat.ble k 186)) (Nat.ble k 187)) (Bool.rec (Bool.rec 4 0 (Nat.ble k 183)) (Bool.rec 5 (Bool.rec 6 2 (Nat.ble k 180)) (Nat.ble k 181)) (Nat.ble k 182)) (Nat.ble k 184)) (Bool.rec (Bool.rec (Bool.rec 5 6 (Nat.ble k 178)) (Bool.rec 4 (Bool.rec 4 5 (Nat.ble k 175)) (Nat.ble k 176)) (Nat.ble k 177)) (Bool.rec (Bool.rec 4 (Bool.rec 3 5 (Nat.ble k 172)) (Nat.ble k 173)) (Bool.rec 4 (Bool.rec 3 4 (Nat.ble k 169)) (Nat.ble k 170)) (Nat.ble k 171)) (Nat.ble k 174)) (Nat.ble k 179)) (Nat.ble k 189)) (Nat.ble k 210)) (Nat.ble k 252)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec 0 1 (Nat.ble k 167)) (Bool.rec 1 2 (Nat.ble k 165)) (Nat.ble k 166)) (Bool.rec (Bool.rec 0 2 (Nat.ble k 162)) (Bool.rec 0 (Bool.rec 1 2 (Nat.ble k 159)) (Nat.ble k 160)) (Nat.ble k 161)) (Nat.ble k 163)) (Bool.rec (Bool.rec 2 (Bool.rec 6 (Bool.rec 5 0 (Nat.ble k 154)) (Nat.ble k 155)) (Nat.ble k 156)) (Bool.rec (Bool.rec 3 (Bool.rec 3 1 (Nat.ble k 151)) (Nat.ble k 152)) (Bool.rec 6 (Bool.rec 0 2 (Nat.ble k 148)) (Nat.ble k 149)) (Nat.ble k 150)) (Nat.ble k 153)) (Nat.ble k 158)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec 3 6 (Nat.ble k 146)) (Bool.rec 1 (Bool.rec 1 6 (Nat.ble k 143)) (Nat.ble k 144)) (Nat.ble k 145)) (Bool.rec (Bool.rec 1 6 (Nat.ble k 141)) (Bool.rec 4 (Bool.rec 3 1 (Nat.ble k 138)) (Nat.ble k 139)) (Nat.ble k 140)) (Nat.ble k 142)) (Bool.rec (Bool.rec (Bool.rec 3 2 (Nat.ble k 136)) (Bool.rec 6 (Bool.rec 3 6 (Nat.ble k 133)) (Nat.ble k 134)) (Nat.ble k 135)) (Bool.rec (Bool.rec 1 (Bool.rec 0 3 (Nat.ble k 130)) (Nat.ble k 131)) (Bool.rec 2 (Bool.rec 0 2 (Nat.ble k 127)) (Nat.ble k 128)) (Nat.ble k 129)) (Nat.ble k 132)) (Nat.ble k 137)) (Nat.ble k 147)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec 4 3 (Nat.ble k 125)) (Bool.rec 4 (Bool.rec 6 3 (Nat.ble k 122)) (Nat.ble k 123)) (Nat.ble k 124)) (Bool.rec (Bool.rec 1 5 (Nat.ble k 120)) (Bool.rec 5 (Bool.rec 0 3 (Nat.ble k 117)) (Nat.ble k 118)) (Nat.ble k 119)) (Nat.ble k 121)) (Bool.rec (Bool.rec (Bool.rec 0 5 (Nat.ble k 115)) (Bool.rec 0 (Bool.rec 4 3 (Nat.ble k 112)) (Nat.ble k 113)) (Nat.ble k 114)) (Bool.rec (Bool.rec 6 (Bool.rec 5 6 (Nat.ble k 109)) (Nat.ble k 110)) (Bool.rec 5 (Bool.rec 0 5 (Nat.ble k 106)) (Nat.ble k 107)) (Nat.ble k 108)) (Nat.ble k 111)) (Nat.ble k 116)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec 1 2 (Nat.ble k 104)) (Bool.rec 1 6 (Nat.ble k 102)) (Nat.ble k 103)) (Bool.rec (Bool.rec 2 5 (Nat.ble k 99)) (Bool.rec 6 (Bool.rec 1 4 (Nat.ble k 96)) (Nat.ble k 97)) (Nat.ble k 98)) (Nat.ble k 100)) (Bool.rec (Bool.rec (Bool.rec 4 2 (Nat.ble k 94)) (Bool.rec 1 (Bool.rec 4 5 (Nat.ble k 91)) (Nat.ble k 92)) (Nat.ble k 93)) (Bool.rec (Bool.rec 2 (Bool.rec 6 4 (Nat.ble k 88)) (Nat.ble k 89)) (Bool.rec 4 (Bool.rec 5 3 (Nat.ble k 85)) (Nat.ble k 86)) (Nat.ble k 87)) (Nat.ble k 90)) (Nat.ble k 95)) (Nat.ble k 105)) (Nat.ble k 126)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec 0 1 (Nat.ble k 83)) (Bool.rec 2 (Bool.rec 2 1 (Nat.ble k 80)) (Nat.ble k 81)) (Nat.ble k 82)) (Bool.rec (Bool.rec 2 6 (Nat.ble k 78)) (Bool.rec 0 (Bool.rec 3 6 (Nat.ble k 75)) (Nat.ble k 76)) (Nat.ble k 77)) (Nat.ble k 79)) (Bool.rec (Bool.rec (Bool.rec 2 6 (Nat.ble k 73)) (Bool.rec 1 (Bool.rec 1 4 (Nat.ble k 70)) (Nat.ble k 71)) (Nat.ble k 72)) (Bool.rec (Bool.rec 1 (Bool.rec 2 3 (Nat.ble k 67)) (Nat.ble k 68)) (Bool.rec 1 (Bool.rec 3 0 (Nat.ble k 64)) (Nat.ble k 65)) (Nat.ble k 66)) (Nat.ble k 69)) (Nat.ble k 74)) (Bool.rec (Bool.rec (Bool.rec 4 (Bool.rec 3 (Bool.rec 5 0 (Nat.ble k 59)) (Nat.ble k 60)) (Nat.ble k 61)) (Bool.rec 0 (Bool.rec 3 5 (Nat.ble k 55)) (Nat.ble k 56)) (Nat.ble k 58)) (Bool.rec (Bool.rec (Bool.rec 5 2 (Nat.ble k 52)) (Bool.rec 6 (Bool.rec 2 6 (Nat.ble k 49)) (Nat.ble k 50)) (Nat.ble k 51)) (Bool.rec (Bool.rec 4 (Bool.rec 2 4 (Nat.ble k 46)) (Nat.ble k 47)) (Bool.rec 2 (Bool.rec 4 5 (Nat.ble k 43)) (Nat.ble k 44)) (Nat.ble k 45)) (Nat.ble k 48)) (Nat.ble k 53)) (Nat.ble k 63)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec 0 2 (Nat.ble k 41)) (Bool.rec 1 (Bool.rec 6 3 (Nat.ble k 38)) (Nat.ble k 39)) (Nat.ble k 40)) (Bool.rec (Bool.rec 2 1 (Nat.ble k 36)) (Bool.rec 4 (Bool.rec 2 1 (Nat.ble k 33)) (Nat.ble k 34)) (Nat.ble k 35)) (Nat.ble k 37)) (Bool.rec (Bool.rec (Bool.rec 0 4 (Nat.ble k 31)) (Bool.rec 5 (Bool.rec 0 3 (Nat.ble k 28)) (Nat.ble k 29)) (Nat.ble k 30)) (Bool.rec (Bool.rec 5 2 (Nat.ble k 26)) 4 (Nat.ble k 24)) (Nat.ble k 27)) (Nat.ble k 32)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec 0 1 (Nat.ble k 20)) (Bool.rec 3 (Bool.rec 1 2 (Nat.ble k 17)) (Nat.ble k 18)) (Nat.ble k 19)) (Bool.rec (Bool.rec 0 (Bool.rec 5 3 (Nat.ble k 14)) (Nat.ble k 15)) (Bool.rec 2 4 (Nat.ble k 12)) (Nat.ble k 13)) (Nat.ble k 16)) (Bool.rec (Bool.rec 1 (Bool.rec 0 (Bool.rec 3 4 (Nat.ble k 6)) (Nat.ble k 7)) (Nat.ble k 8)) (Bool.rec (Bool.rec 1 (Bool.rec 0 4 (Nat.ble k 3)) (Nat.ble k 4)) 0 (Nat.ble k 2)) (Nat.ble k 5)) (Nat.ble k 10)) (Nat.ble k 21)) (Nat.ble k 42)) (Nat.ble k 84)) (Nat.ble k 168)) (Nat.ble k 336))

def fold389 (r : Nat) : Nat :=
  Bool.rec (Nat.sub 389 r) r (Nat.ble r 194)

def xiShift (c d : Nat) : Nat :=
  p1HalfAt (fold389 (Nat.mod (Nat.mul d (invHalfAt (fold389 c))) 389))

def neg389 (x : Nat) : Nat :=
  Bool.rec (Nat.sub 389 x) 0 (Nat.beq x 0)

def checkSymbol (c d : Nat) : Bool :=
  let v := xiShift c d
  let nc := neg389 c
  let nd := neg389 d
  let ncd := (nc + nd) % 389
  let c2 := (2 * c) % 389
  let d2 := (2 * d) % 389
  let cd := (c + d) % 389
  (v + xiShift d nc == 4) &&
  (v + xiShift d ncd + xiShift ncd c == 6) &&
  (xiShift c nd == v) &&
  (xiShift c d2 + xiShift c2 d + xiShift c2 cd + xiShift cd d2 + 2 * v == 12)

def checkInvHalf : Nat → Nat → Bool
  | 0, _ => Nat.beq (invHalfAt 0) 0
  | Nat.succ cnt, c =>
    Bool.and (Nat.beq (Nat.mod (Nat.mul c (invHalfAt c)) 389) 1) (checkInvHalf cnt (Nat.add c 1))

def checkSymbolsDC : Nat → Nat → Nat → Bool
  | _, _, 0 => true
  | 0, lo, _ => checkSymbol 1 lo
  | Nat.succ fuel, lo, len =>
    Bool.rec
      (let half := Nat.div len 2
       Bool.and (checkSymbolsDC fuel lo half) (checkSymbolsDC fuel (Nat.add lo half) (Nat.sub len half)))
      (checkSymbol 1 lo)
      (Nat.beq len 1)

def checkTeich107 : Nat → Nat → Bool
  | 0, _ => true
  | Nat.succ cnt, a =>
    Bool.and (Nat.beq (teich107At a) (powModAux 8 a 107 11449 1)) (checkTeich107 cnt (Nat.add a 1))

def checkDlogWalk (f : Nat → Nat) (ell g p : Nat) : Nat → Nat → Nat → Bool
  | 0, _, cur => Nat.beq cur 1
  | Nat.succ cnt, k, cur =>
    Bool.and (Nat.beq (f cur) (Nat.mod k p))
      (Bool.and (Bool.or (Nat.beq k 0) (Bool.not (Nat.beq cur 1)))
        (checkDlogWalk f ell g p cnt (Nat.add k 1) (Nat.mod (Nat.mul cur g) ell)))

theorem tables_and_manin_T2_certified :
    checkInvHalf 194 1 = true ∧
    checkSymbol 0 1 = true ∧
    checkSymbolsDC 9 0 389 = true ∧
    xiShift 1 0 = 2 ∧
    xiShift 1 5 = 0 ∧
    checkTeich107 53 1 = true ∧
    dl113At 0 = 0 ∧
    checkDlogWalk dl113At 113 3 7 112 0 1 = true ∧
    dl673At 0 = 0 ∧
    checkDlogWalk dl673At 673 5 7 672 0 1 = true := by
  decide

def cfOff100 : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, acc => acc
  | Nat.succ fuel, x, y, qm2, qm1, acc =>
    Bool.rec
      (let a := Nat.div x y
       let r := Nat.mod x y
       let qk := Nat.mod (Nat.add (Nat.mul a qm1) qm2) 389
       let sh := p1HalfAt (fold389 (Nat.mod (Nat.mul qm1 (invHalfAt (fold389 qk))) 389))
       cfOff100 fuel y r qm1 qk (Nat.sub (Nat.add acc sh) 2))
      acc
      (Nat.beq y 0)

def eval107Leaf (idx : Nat) : Nat :=
  let a  := Nat.add 1 (Nat.div idx 107)
  let j  := Nat.mod idx 107
  let bj := Nat.mod (Nat.mul (teich107At a) (Nat.add 1 (Nat.mul 107 j))) 11449
  let vOff := cfOff100 22 11449 bj 0 1 100
  let vMod := Nat.mod (Nat.add vOff 7) 107
  let bin2 := Nat.mod (Nat.div (Nat.mul j (Nat.sub j 1)) 2) 107
  Nat.add (Nat.mul vOff 1000000000000)
    (Nat.add (Nat.mul (Nat.mod (Nat.mul j vMod) 107) 1000000)
             (Nat.mod (Nat.mul bin2 vMod) 107))

def sum107DC : Nat → Nat → Nat → Nat
  | _, _, 0 => 0
  | 0, idx, _ => eval107Leaf idx
  | Nat.succ fuel, lo, len =>
    Bool.rec
      (let half := Nat.div len 2
       Nat.add (sum107DC fuel lo half) (sum107DC fuel (Nat.add lo half) (Nat.sub len half)))
      (eval107Leaf lo)
      (Nat.beq len 1)

theorem s107_c0 : sum107DC 11    0 1418 = 141800059381057867 := by decide
theorem s107_c1 : sum107DC 11 1418 1418 = 141802057179056637 := by decide
theorem s107_c2 : sum107DC 11 2836 1418 = 141793057337057648 := by decide
theorem s107_c3 : sum107DC 11 4254 1417 = 141705055832055908 := by decide

def sum107Chunked : Nat :=
  sum107DC 11 0 1418 + sum107DC 11 1418 1418 + sum107DC 11 2836 1418 + sum107DC 11 4254 1417

def unpack107 (tot : Nat) : Nat × Nat × Nat :=
  (tot / 1000000000000, ((tot / 1000000) % 1000000) % 107, (tot % 1000000) % 107)

theorem supersing_p107_kernel_certified :
    IsPrime 107 ∧
    psiModP389 0 (-1) 107 54 = 0 ∧
    (psiModP389 0 (-1) 107 27 != 0) = true ∧
    (psiModP389 0 (-1) 107 18 != 0) = true ∧
    (1418 + 1418 + 1418 + 1417 = 53 * 107) ∧
    unpack107 sum107Chunked = (567100, 0, 43) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  unfold sum107Chunked
  rw [s107_c0, s107_c1, s107_c2, s107_c3]
  decide

theorem hasse_pins_m_107 {N : Nat} (hdvd : 54 ∣ N)
    (hL : 108 - 20 ≤ N) (hU : N ≤ 108 + 20) : N = 108 :=
  unique_multiple_in_hasse_window (k := 2) hdvd hL hU (by decide) (by decide)

def evalK7Leaf (a : Nat) : Nat :=
  let r1 := Nat.mod a 113
  let r2 := Nat.mod a 673
  Bool.rec
    (let c := Nat.mod (Nat.mul (dl113At r1) (dl673At r2)) 7
     Bool.rec
       (let v := Nat.mod (Nat.add (cfOff100 26 76049 a 0 1 100) 5) 7
        Nat.mod (Nat.mul (Nat.mul 2 v) c) 7)
       0
       (Nat.beq c 0))
    0
    (Bool.or (Nat.beq r1 0) (Nat.beq r2 0))

def sumKurihara7DC : Nat → Nat → Nat → Nat
  | _, _, 0 => 0
  | 0, a, _ => evalK7Leaf a
  | Nat.succ fuel, lo, len =>
    Bool.rec
      (let half := Nat.div len 2
       Nat.mod (Nat.add (sumKurihara7DC fuel lo half) (sumKurihara7DC fuel (Nat.add lo half) (Nat.sub len half))) 7)
      (evalK7Leaf lo)
      (Nat.beq len 1)

theorem k7_c00 : sumKurihara7DC 12     1 2377 = 3 := by decide
theorem k7_c01 : sumKurihara7DC 12  2378 2377 = 1 := by decide
theorem k7_c02 : sumKurihara7DC 12  4755 2377 = 3 := by decide
theorem k7_c03 : sumKurihara7DC 12  7132 2377 = 5 := by decide
theorem k7_c04 : sumKurihara7DC 12  9509 2377 = 5 := by decide
theorem k7_c05 : sumKurihara7DC 12 11886 2377 = 6 := by decide
theorem k7_c06 : sumKurihara7DC 12 14263 2377 = 6 := by decide
theorem k7_c07 : sumKurihara7DC 12 16640 2377 = 4 := by decide

end

end BSD2Certs
