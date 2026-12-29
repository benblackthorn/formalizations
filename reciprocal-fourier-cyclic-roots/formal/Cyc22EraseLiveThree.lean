module

public import Cyc22EraseLiveCorner

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Deck
open scoped BigOperators Classical
open Split (component in_layer)
open Split.Dyad (chi)

variable {q : ℂ} {M : Finset Key} {Y : Finset G} {I H : Suit}
    {K : Type} [CommRing K]

/-- Two by two minor in the first two nonbase columns. -/
@[expose] def minor (D : Key → Key → K) (I : Suit) (x y : Key) : K :=
  D x I.b * D y I.c - D x I.c * D y I.b

/-- Three by three minor on the nonbase positions of the two suits. -/
@[expose] def minor3 (D : Key → Key → K) (I H : Suit) : K :=
  minor D I H.b H.c * D H.d I.d +
  minor D I H.c H.d * D H.b I.d -
  minor D I H.b H.d * D H.c I.d

theorem wedge (D : Key → Key → K) (z : Key → K)
    (null : ∀ y ∈ H.keys, test D I z y = 0) :
    minor3 D I H * z I.d = 0 := by
  calc
    _ = minor D I H.b H.c * test D I z H.d +
        minor D I H.c H.d * test D I z H.b -
        minor D I H.b H.d * test D I z H.c := by
          unfold minor3 minor test
          ring
    _ = 0 := by
      rw [null H.b (by simp [Suit.keys]),null H.c (by simp [Suit.keys]),
        null H.d (by simp [Suit.keys])]
      ring

/-- Centered cost matrix at the distinguished suit positions. -/
@[expose] def bill (u : Key → K) (M : Finset Key) (I H : Suit) :=
  corner (cost u M) I H

/-- Determinant of the centered cost on the nonbase rows and columns. -/
@[expose] def ticket (u : Key → K) (M : Finset Key) (I H : Suit) :=
  minor3 (bill u M I H) I H

theorem vanishing (hq : IsPrimitiveRoot q 22) (no : 0 ∉ M) (off : 1 ∉ M)
    (src : Live q (rows M) Y) (labels : Fields Y I H) (f : I.Proper) :
    ticket (chi q) M I H = 0 := by
  obtain ⟨h,w,line⟩ := src.2.2.2
  have nz : component w true I.d ≠ 0 := by
    apply (line.2.1 _).mpr
    erw [← in_layer,labels.1]
    exact (show I.d ∈ I.keys by simp [Suit.keys])
  have killed := wedge _ _ (along_right hq no off line labels f)
  exact (mul_eq_zero.mp killed).resolve_right nz

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Deck
end
