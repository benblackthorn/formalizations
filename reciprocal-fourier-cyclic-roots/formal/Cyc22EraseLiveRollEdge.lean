module

public import Cyc22EraseLiveBorder

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Deck
open scoped BigOperators Classical

variable {K : Type} [CommRing K] {u : Key → K}

/-- Translation of a cyclic coefficient array. -/
@[expose] def rollBy (p : Roll) (x : Key) : Roll := fun k => p (k-x)

theorem read_roll (hu : Character u) (p : Roll) (x : Key) :
    value u (rollBy p x) = value u p * u x := by
  unfold value rollBy
  rw [Finset.sum_mul]
  refine Finset.sum_bij (fun k _ => k-x) (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ eq => by simpa only [sub_add_cancel] using congrArg (· + x) eq) ?_ ?_
  · intro y _
    exact ⟨y+x,Finset.mem_univ _,add_sub_cancel_right _ _⟩
  · intro k _
    rw [mul_assoc,← hu,sub_add_cancel]

/-- Difference of two translates at doubled key positions. -/
@[expose] def spoke (p : Roll) (I : Suit) (i : Key) :=
  rollBy p (2*i) - rollBy p (2*I.a)

theorem read_spoke (hu : Character u) (p : Roll) (I : Suit) (i : Key) :
    value u (spoke p I i) = value u p * rise u I i := by
  rw [spoke,read_diff,read_roll hu,read_roll hu,rise,mul_sub]

/-- Suit with the three nonbase entries rotated left. -/
@[expose] def tail (I : Suit) : Suit := ⟨I.a,I.c,I.d,I.b⟩
/-- Suit with the last two coordinates exchanged. -/
@[expose] def sides (I : Suit) : Suit := ⟨I.a,I.b,I.d,I.c⟩

/-- Combination of translated convolution minors for the border calculation. -/
@[expose] def rollEdge (M : Finset Key) (I H : Suit) : Roll :=
  let D := signedCorner M I H
  spoke (bars D I H.b H.c) I I.d +
  spoke (bars D (tail I) H.b H.c) I I.b -
  spoke (bars D (sides I) H.b H.c) I I.c

theorem at_edge (hu : Character u) (M : Finset Key) (I H : Suit) :
    value u (rollEdge M I H) = east u M I H := by
  simp only [rollEdge,read_diff,read_add,read_spoke hu,image_bars hu,
    east,border,minor,image_corner,tail,sides]
  ring

theorem zero_edge {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {M : Finset Key} {I H : Suit} (z : ∀ t, rollEdge M I H t = 0) :
    east (Split.Dyad.chi q) M I H = 0 := by
  rw [← at_edge (Split.Dyad.chi_add hq)]
  simp [value,z]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Deck
end
