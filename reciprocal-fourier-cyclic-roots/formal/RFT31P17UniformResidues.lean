module

public import RFT31P17Statement
public import RFT31P17Place

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17

variable {A : Type} [CommRing A] [IsDomain A] [CharZero A] [Algebra.IsIntegral ℤ A]

/-- A labelled integer subtotal must use either zero or all twenty-six
weights if all weights reduce to one at both rational primes. -/
theorem passes_of_two_residues (V : Time → A) (f : A →+* ℂ)
    (hf : Function.Injective f)
    (ones : ∀ (p : ℕ), p = 2 ∨ p = 13 →
      ∀ Q : Ideal A, Q.IsPrime → CharP (A ⧸ Q) p →
        ∀ k : Time, Ideal.Quotient.mk Q (V k) = 1) :
    passes (fun k => f (V k)) := by
  intro S z h
  have hf26 : f (26 : A) = 26 := by
    change f ((26 : ℕ) : A) = ((26 : ℕ) : ℂ)
    exact map_natCast f _
  have hA : (∑ k ∈ S, V k) = 26 * (z : A) := by
    apply hf
    rw [map_sum, map_mul, hf26, map_intCast]
    exact h
  have count (p : ℕ) (hp : p.Prime) (which : p = 2 ∨ p = 13) :
      p ∣ S.card := by
    obtain ⟨Q, hQ, hc⟩ := place A p hp
    let : CharP (A ⧸ Q) p := hc
    let r := Ideal.Quotient.mk Q
    have hp0 : (p : A ⧸ Q) = 0 := CharP.cast_eq_zero _ p
    have h26 : (26 : A ⧸ Q) = 0 := by
      rw [show (26 : A ⧸ Q) = 2 * 13 by norm_num]
      rcases which with e | e
      · subst p
        norm_num only [Nat.cast_ofNat] at hp0
        rw [hp0, zero_mul]
      · subst p
        norm_num only [Nat.cast_ofNat] at hp0
        rw [hp0, mul_zero]
    have hr26 : r (26 : A) = 0 := by
      change r ((26 : ℕ) : A) = 0
      rw [map_natCast]
      exact h26
    have hz := congrArg r hA
    rw [map_sum, map_mul, hr26, zero_mul] at hz
    have hall : ∀ k, r (V k) = 1 := ones p which Q hQ hc
    apply (CharP.cast_eq_zero_iff (A ⧸ Q) p S.card).mp
    simpa only [hall, Finset.sum_const, nsmul_eq_mul, mul_one] using hz
  have hc : Fintype.card Time = 26 := ZMod.card 26
  have hb : S.card ≤ 26 := by
    simpa only [Finset.card_univ, hc] using S.card_le_univ
  obtain ⟨a, ha⟩ := count 13 (by decide) (Or.inr rfl)
  obtain ⟨b, hb'⟩ := count 2 (by decide) (Or.inl rfl)
  have e : S.card = 0 ∨ S.card = 26 := by omega
  rcases e with hs | hs
  · exact Or.inl (Finset.card_eq_zero.mp hs)
  · exact Or.inr (S.eq_univ_of_card (hs.trans hc.symm))

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17
