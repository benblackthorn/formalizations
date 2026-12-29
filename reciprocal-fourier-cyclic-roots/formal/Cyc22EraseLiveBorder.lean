module

public import Cyc22EraseLiveResidues

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Deck
open scoped BigOperators Classical

variable {K : Type} [CommRing K] {I H : Suit}

/-- Three-row determinant with a supplied last row. -/
@[expose] def border (D : Key → Key → K) (I H : Suit) (r : Key → K) :=
  minor D I H.b H.c * r I.d +
  (D H.c I.b * r I.c - D H.c I.c * r I.b) * D H.b I.d -
  (D H.b I.b * r I.c - D H.b I.c * r I.b) * D H.c I.d

theorem mandatory (D : Key → Key → ℂ) (z r : Key → ℂ)
    (nz : minor D I H.b H.c ≠ 0)
    (null : ∀ y ∈ H.keys, test D I z y = 0)
    (on : r I.b*z I.b+r I.c*z I.c+r I.d*z I.d ≠ 0) :
    border D I H r ≠ 0 := by
  have eqn : border D I H r * z I.d =
      minor D I H.b H.c * (r I.b*z I.b+r I.c*z I.c+r I.d*z I.d) := by
    calc
      _ = minor D I H.b H.c * (r I.b*z I.b+r I.c*z I.c+r I.d*z I.d) +
          (D H.c I.b*r I.c-D H.c I.c*r I.b) * test D I z H.b -
          (D H.b I.b*r I.c-D H.b I.c*r I.b) * test D I z H.c := by
            unfold border minor test
            ring
      _ = _ := by
        rw [null H.b (by simp [Suit.keys]),null H.c (by simp [Suit.keys]),
          mul_zero,mul_zero,add_zero,sub_zero]
  intro bad
  rw [bad,zero_mul] at eqn
  exact mul_ne_zero nz on eqn.symm

/-- Difference from the base value at doubled arguments. -/
@[expose] def rise (u : Key → K) (I : Suit) (i : Key) := u (2*i) - u (2*I.a)

/-- Bordered determinant of the centered cost using doubled argument differences. -/
@[expose] def east (u : Key → K) (M : Finset Key) (I H : Suit) :=
  border (bill u M I H) I H (rise u I)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Deck
end
