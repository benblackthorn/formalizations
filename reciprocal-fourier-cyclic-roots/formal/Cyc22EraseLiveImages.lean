module

public import Cyc22EraseLiveRoll

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Deck
open scoped BigOperators Classical

variable {K : Type} [CommRing K]

/-- Additive-to-multiplicative law for the input function. -/
abbrev Character (u : Key → K) := ∀ x y, u (x+y) = u x * u y

/-- Double differences of the integer coefficient array. -/
@[expose] def signedCorner (M : Finset Key) (I H : Suit) : Key → Key → Roll :=
  corner (book M) I H

/-- Two-row minor with multiplication given by cyclic convolution. -/
@[expose] def bars (D : Key → Key → Roll) (I : Suit) (x y : Key) : Roll :=
  spin (D x I.b) (D y I.c) - spin (D x I.c) (D y I.b)

/-- Three-row determinant over the ring of cyclic coefficient arrays. -/
@[expose] def bands (D : Key → Key → Roll) (I H : Suit) : Roll :=
  spin (bars D I H.b H.c) (D H.d I.d) +
  spin (bars D I H.c H.d) (D H.b I.d) -
  spin (bars D I H.b H.d) (D H.c I.d)

theorem image_corner (u : Key → K) (M : Finset Key) (I H : Suit) (x i : Key) :
    value u (signedCorner M I H x i) = bill u M I H x i := by
  simp only [signedCorner,bill,corner,read_diff,read_book]

theorem image_bars {u : Key → K} (hu : Character u) (D : Key → Key → Roll)
    (I : Suit) (x y : Key) :
    value u (bars D I x y) = minor (fun t i => value u (D t i)) I x y := by
  simp only [bars,read_diff,read_spin hu,minor]

theorem image_bands {u : Key → K} (hu : Character u) (D : Key → Key → Roll)
    (I H : Suit) :
    value u (bands D I H) = minor3 (fun t i => value u (D t i)) I H := by
  simp only [bands,read_diff,read_add,read_spin hu,image_bars hu,minor3]

theorem image_ticket {u : Key → K} (hu : Character u) (M : Finset Key) (I H : Suit) :
    value u (bands (signedCorner M I H) I H) = ticket u M I H := by
  rw [image_bands hu]
  unfold ticket
  have eqn : (fun t i => value u (signedCorner M I H t i)) = bill u M I H :=
    funext fun t => funext fun i => image_corner _ _ _ _ t i
  rw [eqn]

theorem main_pivot {u : Key → K} (hu : Character u) (M : Finset Key) (I H : Suit) :
    value u (bars (signedCorner M I H) I H.b H.c) =
      minor (bill u M I H) I H.b H.c := by
  simp only [image_bars hu,minor,image_corner]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Deck
end
