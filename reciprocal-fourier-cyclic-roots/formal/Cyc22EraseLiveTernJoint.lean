module

public import Cyc22EraseLiveTernRoll

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators Classical
open Deck (Suit Character value Roll spin read_add read_diff read_spin)

variable {K : Type} [CommRing K] {u : Key → K}

/-- Coefficient array retained only at a matching key. -/
@[expose] def coefficient (p : Roll) (i j : Key) : Roll := if j=i then p else 0

/-- Sum of the coefficient arrays attached to a selected suit position. -/
@[expose] def point (H : Suit) (l : Four Roll) (i : Key) : Roll :=
  coefficient l.a i H.a + coefficient l.b i H.b +
  coefficient l.c i H.c + coefficient l.d i H.d

/-- Convolution pairing of one coefficient vector with samples from the other. -/
@[expose] def jointR (I H : Suit) (z l : Four Roll) : Roll :=
  spin z.a (point H l I.a) + spin z.b (point H l I.b) +
  spin z.c (point H l I.c) + spin z.d (point H l I.d)

theorem read_coefficient (u : Key → K) (p : Roll) (i j : Key) :
    value u (coefficient p i j) = value u p * pulse i j := by
  by_cases e : j = i
  · simp [coefficient,pulse,e]
  · simp [coefficient,pulse,e,read_zero]

theorem read_point (u : Key → K) (H : Suit) (l : Four Roll) (i : Key) :
    value u (point H l i) = sample H (decode u l) i := by
  simp only [sample, dot, decode, point, read_add, read_coefficient]

theorem read_joint (hu : Character u) (I H : Suit) (z l : Four Roll) :
    value u (jointR I H z l) = joint I H (decode u z) (decode u l) := by
  simp only [jointR, read_add, read_spin hu, read_point, joint, dot, decode]

/-- Integer scalar multiple of a cyclic coefficient array. -/
@[expose] def multiple (n : ℤ) (p : Roll) : Roll := fun k => n*p k

theorem read_multiple (u : Key → K) (n : ℤ) (p : Roll) :
    value u (multiple n p) = (n:K)*value u p := by
  simp only [value, multiple, Int.cast_mul, mul_assoc, Finset.mul_sum]

/-- Paired focus convolutions doubled and corrected by eleven times the joint pairing. -/
@[expose] def resultR (P R : Three) (I H : Suit) : Roll :=
  multiple 2 (spin (focusR P I 1) (focusR R.neg H (-1)) +
    spin (focusR P I 10) (focusR R.neg H (-10))) -
  multiple 11 (jointR I H (axisR P I) (axisR R.neg H))

theorem read_result (hu : Character u) (P R : Three) (I H : Suit) :
    value u (resultR P R I H) = result u P R I H := by
  simp only [resultR, read_diff, read_multiple, Int.cast_ofNat, read_add,
    read_spin hu, read_focus hu, read_joint hu, read_axis hu, result]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
