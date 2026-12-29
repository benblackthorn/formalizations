module

public import Cyc22EraseLiveTernRequired
public import Cyc22EraseLiveRollEdge

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators Classical
open Deck (Suit Character value Roll rollBy read_add read_diff read_single read_roll)

variable {K : Type} [CommRing K] {u : Key → K}

theorem read_neg (u : Key → K) (p : Roll) : value u (-p) = -value u p := by
  simp only [value, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]

theorem read_zero (u : Key → K) : value u 0 = 0 := by simp [value]

/-- Cyclic coefficient array of a three-row character determinant. -/
@[expose] def detR (P : Three) (x y z : Key) : Roll :=
  Deck.singleton (P.a*x + P.b*y + P.c*z) +
  Deck.singleton (P.a*y + P.b*z + P.c*x) +
  Deck.singleton (P.a*z + P.b*x + P.c*y) -
  (Deck.singleton (P.a*z + P.b*y + P.c*x) +
   Deck.singleton (P.a*y + P.b*x + P.c*z) +
   Deck.singleton (P.a*x + P.b*z + P.c*y))

/-- Four signed character minors with cyclic coefficient entries. -/
@[expose] def axisR (P : Three) (I : Suit) : Four Roll :=
  ⟨detR P I.b I.c I.d, -detR P I.a I.c I.d,
   detR P I.a I.b I.d, -detR P I.a I.b I.c⟩

/-- Shifted sum of the four cyclic cofactor arrays. -/
@[expose] def focusR (P : Three) (I : Suit) (x : Key) : Roll :=
  rollBy (axisR P I).a (x*I.a) + rollBy (axisR P I).b (x*I.b) +
  rollBy (axisR P I).c (x*I.c) + rollBy (axisR P I).d (x*I.d)

/-- Evaluation of each of four cyclic arrays against the input function. -/
@[expose] def decode (u : Key → K) (z : Four Roll) : Four K :=
  ⟨value u z.a,value u z.b,value u z.c,value u z.d⟩

theorem read_det (hu : Character u) (P : Three) (x y z : Key) :
    value u (detR P x y z) = det (ray u P.a) (ray u P.b) (ray u P.c) x y z := by
  have add (x y : Key) : u (x+y) = u x*u y := hu x y
  simp only [detR, read_diff, read_add, read_single, add, det, ray]

theorem read_axis (hu : Character u) (P : Three) (I : Suit) :
    decode u (axisR P I) = axis u P I := by
  simp only [decode, axisR, read_neg, read_det hu, axis, cof]

theorem first_axis (hu : Character u) (P : Three) (I : Suit) :
    value u (axisR P I).a = (axis u P I).a :=
  congrArg Four.a (read_axis hu P I)

theorem read_focus (hu : Character u) (P : Three) (I : Suit) (x : Key) :
    value u (focusR P I x) = focus u P I x := by
  rw [focus, ← read_axis hu]
  simp only [focusR, read_add, read_roll hu, dot, decode, ray]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
