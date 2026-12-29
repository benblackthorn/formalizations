module

public import RFT31LastCardLabels

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open CongruenceTorus HalfGuard AnchorSlot

variable {ξ u t ω : ℂ} {a p m k : ℕ} {S : Finset Label} {q : ℤ} {i : Fin 29} {b : Bool}

theorem thirteen_bits (hξ : IsPrimitiveRoot ξ conductor) {r : ℕ}
    (h : obstruction (individual i b (normU ξ) (normW ξ) (ξ^a)) S r) :
    S.card = 13 := by
  obtain ⟨hn, hp, _, _, he⟩ := h
  have hx : (∑ k ∈ S, individual i b (normU ξ) (normW ξ) (ξ^a) k) =
      ((26*(r : ℤ) : ℤ) : ℂ) := by simpa only [Int.cast_mul, Int.cast_natCast,
        Int.cast_ofNat] using he
  have hh := project_labels card_admissible hξ hx
  have hz : (26 : ZMod 13) = 0 := by decide
  simp only [folded_one hξ, Finset.sum_const, nsmul_eq_mul, mul_one, Int.cast_mul,
    Int.cast_ofNat, hz, zero_mul] at hh
  have h₁ := (ZMod.natCast_eq_zero_iff S.card 13).mp hh
  have h₂ := Finset.card_pos.mpr hn
  have h₃ : S ⊂ Finset.univ :=
    ⟨Finset.subset_univ _, fun h' => hp (Finset.Subset.antisymm (Finset.subset_univ _) h')⟩
  have h₄ := Finset.card_lt_card h₃
  rw [show (Finset.univ : Finset Label).card = 26 by simp [Label, ZMod.card]] at h₄
  omega

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry
