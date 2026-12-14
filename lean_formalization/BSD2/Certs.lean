import BSD2.CertsMid

/-!
# `BSDRank2Certs.lean` — Extended Zero-Axiom In-Kernel Certificates for `389a1`

Companion certificate module to `BSDRank2.lean` (pure Lean 4.36.0 core, `0` external imports,
`0` `native_decide`, `0` `sorry`s, `0` custom axioms). Imports `BSDRank2CertsBase` and `BSDRank2CertsMid`
(certifying all lookup tables + Manin/Hecke `T₂ = -2` relations, `supersing_p107_kernel_certified`
at `p = 107`, and chunks `0..11` of `p = 7`), completes chunks `12..15`, and proves
`kurihara_p7_kernel_certified` (`δ̃_{76049}(389a1) ≡ 2 ≢ 0 (mod 7)`).
-/

namespace BSD2Certs

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def noFactorDC (p : Nat) : Nat → Nat → Nat → Bool
  | _, _, 0 => true
  | 0, lo, _ => p % lo != 0
  | fuel + 1, lo, len =>
    if len == 1 then p % lo != 0
    else
      let half := len / 2
      noFactorDC p fuel lo half && noFactorDC p fuel (lo + half) (len - half)

theorem noFactorDC_sound {p fuel lo len : Nat} (hfuel : len ≤ 2 ^ fuel)
    (h : noFactorDC p fuel lo len = true) :
    ∀ k, lo ≤ k → k < lo + len → ¬ (k ∣ p) := by
  induction fuel generalizing lo len with
  | zero =>
    intro k hlo hhi hdvd
    have hlen1 : len = 0 ∨ len = 1 := by simp [Nat.pow_zero] at hfuel; omega
    rcases hlen1 with rfl | rfl
    · omega
    · have hk : k = lo := by omega
      subst hk; unfold noFactorDC at h; simp [bne_iff_ne] at h
      obtain ⟨q, hq⟩ := hdvd
      exact h (by rw [hq]; exact Nat.mul_mod_right k q)
  | succ f ih =>
    intro k hlo hhi hdvd
    by_cases hlen0 : len = 0
    · subst hlen0; omega
    · by_cases hlen1 : len = 1
      · subst hlen1
        have hk : k = lo := by omega
        subst hk; unfold noFactorDC at h; simp [bne_iff_ne] at h
        obtain ⟨q, hq⟩ := hdvd
        exact h (by rw [hq]; exact Nat.mul_mod_right k q)
      · unfold noFactorDC at h
        cases hlen_eq : len with
        | zero => contradiction
        | succ m =>
          simp [hlen_eq] at hlen1 h ⊢
          have hm0 : m ≠ 0 := by omega
          simp [hm0] at h
          have hpow : m + 1 ≤ 2 * 2 ^ f := by
            rw [Nat.pow_succ, Nat.mul_comm] at hfuel; omega
          let half := (m + 1) / 2
          by_cases hk_left : k < lo + half
          · exact ih (by omega) h.1 k hlo hk_left hdvd
          · exact ih (by omega) h.2 k (by omega) (by omega) hdvd

theorem isPrime_of_dc_cert {p B fuel : Nat}
    (hcert : (decide (2 ≤ p) && decide (2 ≤ B) && decide (p < B * B) &&
              decide (B - 2 ≤ 2 ^ fuel) && noFactorDC p fuel 2 (B - 2)) = true) :
    IsPrime p := by
  simp [Bool.and_eq_true] at hcert
  obtain ⟨⟨⟨⟨hp2, hB2⟩, hB⟩, hfuel⟩, hnf⟩ := hcert
  have htrial : ∀ k, 2 ≤ k → k < B → ¬ (k ∣ p) := by
    intro k hk2 hkB
    exact noFactorDC_sound (by omega) hnf k hk2 (by omega)
  refine ⟨hp2, ?_⟩
  intro d _ hdvd
  obtain ⟨q, hq⟩ := hdvd
  by_cases hd1 : d ≤ 1
  · rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · simp at hq; omega
    · exact Or.inl (by omega)
  · by_cases hdB : d < B
    · exfalso; exact htrial d (by omega) hdB ⟨q, hq⟩
    · by_cases hq1 : q ≤ 1
      · rcases Nat.eq_zero_or_pos q with rfl | hqpos
        · simp at hq; omega
        · have : q = 1 := by omega
          subst this; simp at hq; exact Or.inr hq.symm
      · exfalso
        by_cases hqB : q < B
        · exact htrial q (by omega) hqB ⟨d, by rw [Nat.mul_comm]; exact hq⟩
        · have hge : B * B ≤ d * q := Nat.mul_le_mul (by omega) (by omega)
          omega

theorem prime_113 : IsPrime 113 := isPrime_of_dc_cert (B := 11) (fuel := 4) (by decide)
theorem prime_673 : IsPrime 673 := isPrime_of_dc_cert (B := 26) (fuel := 5) (by decide)

noncomputable section

theorem k7_c12 : sumKurihara7DC 12 28525 2377 = 6 := by decide
theorem k7_c13 : sumKurihara7DC 12 30902 2377 = 1 := by decide
theorem k7_c14 : sumKurihara7DC 12 33279 2377 = 4 := by decide
theorem k7_c15 : sumKurihara7DC 12 35656 2369 = 0 := by decide

theorem combine16 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
                   b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 r : Nat}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3)
    (h4 : a4 = b4) (h5 : a5 = b5) (h6 : a6 = b6) (h7 : a7 = b7)
    (h8 : a8 = b8) (h9 : a9 = b9) (h10 : a10 = b10) (h11 : a11 = b11)
    (h12 : a12 = b12) (h13 : a13 = b13) (h14 : a14 = b14) (h15 : a15 = b15)
    (hr : (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11 + b12 + b13 + b14 + b15) % 7 = r) :
    (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15) % 7 = r := by
  subst h0; subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7
  subst h8; subst h9; subst h10; subst h11; subst h12; subst h13; subst h14; subst h15
  exact hr

theorem hasse_pins_m_673 (N : Nat) (h168 : 168 ∣ N) (hL : 623 ≤ N) (hU : N ≤ 725) :
    N = 672 :=
  unique_multiple_in_hasse_window (d := 168) (k := 4) h168 hL hU (by decide) (by decide)

theorem kurihara_p7_kernel_certified :
    IsPrime 113 ∧ IsPrime 673 ∧
    psiModP389 0 (-1) 113 105 = 0 ∧
    (psiModP389 0 (-1) 113 35 != 0) = true ∧
    (psiModP389 0 (-1) 113 21 != 0) = true ∧
    (psiModP389 0 (-1) 113 15 != 0) = true ∧
    psiModP389 1 0 673 168 = 0 ∧
    (psiModP389 1 0 673 84 != 0) = true ∧
    (psiModP389 1 0 673 56 != 0) = true ∧
    (psiModP389 1 0 673 24 != 0) = true ∧
    psiModP389 0 (-1) 673 672 = 0 ∧
    (1 + 15 * 2377 + 2369 - 1 = (113 * 673 - 1) / 2) ∧
    (sumKurihara7DC 12 1 2377 + sumKurihara7DC 12 2378 2377 + sumKurihara7DC 12 4755 2377 +
     sumKurihara7DC 12 7132 2377 + sumKurihara7DC 12 9509 2377 + sumKurihara7DC 12 11886 2377 +
     sumKurihara7DC 12 14263 2377 + sumKurihara7DC 12 16640 2377 + sumKurihara7DC 12 19017 2377 +
     sumKurihara7DC 12 21394 2377 + sumKurihara7DC 12 23771 2377 + sumKurihara7DC 12 26148 2377 +
     sumKurihara7DC 12 28525 2377 + sumKurihara7DC 12 30902 2377 + sumKurihara7DC 12 33279 2377 +
     sumKurihara7DC 12 35656 2369) % 7 = 2 :=
  ⟨prime_113, prime_673,
   by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide,
   by decide, by decide,
   combine16 k7_c00 k7_c01 k7_c02 k7_c03 k7_c04 k7_c05 k7_c06 k7_c07
             k7_c08 k7_c09 k7_c10 k7_c11 k7_c12 k7_c13 k7_c14 k7_c15 (by decide)⟩

end

end BSD2Certs
