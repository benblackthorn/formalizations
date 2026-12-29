module

public import RFT31P17Reduction
public import RFT31P17Place
import RFT31P17Odd
import RFT31P17Characteristic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17

variable {A : Type} [CommRing A] [IsDomain A] [CharZero A] [Algebra.IsIntegral ℤ A]
variable {ξ ω u v : A} {d : ℕ} {S : Finset Time} {z : ℤ}

theorem count_constraint (e : Equations ξ ω u v d)
    (h : (∑ k ∈ S, weight ξ ω u v k) = 26 * (z : A)) : 13 ∣ S.card := by
  obtain ⟨Q, h₁, h₂⟩ := place A 13 (by decide)
  let : Q.IsPrime := h₁
  let : CharP (A ⧸ Q) 13 := h₂
  let f := Ideal.Quotient.mk Q
  have hz : (26 : A ⧸ Q) = 0 := by
    have hp : (13 : A ⧸ Q) = 0 := by
      simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero (A ⧸ Q) 13
    rw [show (26 : A ⧸ Q) = 2 * 13 by ring, hp, mul_zero]
  have E := e.push f
  exact thirteen_mask E.unitSum E.third E.time S (mask_reduction f hz h)

theorem parity_constraint (e : Equations ξ ω u v d)
    (h : (∑ k ∈ S, weight ξ ω u v k) = 26 * (z : A)) : S.card ≠ 13 := by
  obtain ⟨Q, h₁, h₂⟩ := place A 2 (by decide)
  let : Q.IsPrime := h₁
  let : CharP (A ⧸ Q) 2 := h₂
  let f := Ideal.Quotient.mk Q
  have hp : (2 : A ⧸ Q) = 0 := by
    simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero (A ⧸ Q) 2
  have hz : (26 : A ⧸ Q) = 0 := by
    rw [show (26 : A ⧸ Q) = 2 * 13 by ring, hp, zero_mul]
  have E := e.push f
  have hw := E.time.trans (sign_two hp 1)
  have ha := surviving hp E.inverse E.order E.geom
  intro hs
  exact odd_sum hp _ ha (two_residues hp E.unitSum E.third E.inverse hw)
    S hs (mask_reduction f hz h)

theorem integral_screen (e : Equations ξ ω u v d)
    (h : (∑ k ∈ S, weight ξ ω u v k) = 26 * (z : A)) : S = ∅ ∨ S = Finset.univ := by
  have hc : Fintype.card Time = 26 := ZMod.card 26
  have hb := S.card_le_univ
  obtain ⟨n, hn⟩ := count_constraint e h
  have hp := parity_constraint e h
  have he : S.card = 0 ∨ S.card = 26 := by omega
  rcases he with hs | hs
  · exact Or.inl (Finset.card_eq_zero.mp hs)
  · exact Or.inr (S.eq_univ_of_card (hs.trans hc.symm))

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17
