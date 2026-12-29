module

public import Cyc22EraseLiveThreeBase

public section

/- A nonzero pivot only licenses an exact support comparison. A flat pivot
   never converts a failed comparison into an exclusion. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Probe
open scoped BigOperators Classical
open First (Packet value flat)

/-- Alternating convolution minor on two keys. -/
@[expose] def area (a b : Form) (i j : Axis) : Packet :=
  times (a i) (b j) - times (a j) (b i)

/-- Convolution minor on the last two triad positions. -/
@[expose] def pivot (t : Triad) (a b : Form) : Packet := area a b t.2.1 t.2.2

/-- Three-form convolution determinant on a triad. -/
@[expose] def volume (t : Triad) (a b c : Form) : Packet :=
  times (c t.1) (pivot t a b) +
  times (c t.2.1) (area a b t.2.2 t.1) +
  times (c t.2.2) (area a b t.1 t.2.1)

variable {q : ℂ} {t : Triad} {f : Axis → ℂ} {a b : Form}

theorem area_read (hq : IsPrimitiveRoot q 22) (a b : Form) (i j : Axis) :
    value q (area a b i j) =
      value q (a i)*value q (b j) - value q (a j)*value q (b i) := by
  rw [area,sub,multiply hq,multiply hq]

theorem scale_volume (hq : IsPrimitiveRoot q 22) (sep : Separate t)
    (off : Off t f) (one : act q f a = 0) (two : act q f b = 0) (c : Form) :
    f t.1 * value q (volume t a b c) = value q (pivot t a b) * act q f c := by
  rw [three q sep off] at one two
  obtain ⟨e,g⟩ := three_coeff one two
  rw [three q sep off]
  simp only [volume,add,multiply hq,pivot,area_read hq]
  calc
    _ = value q (c t.1) *
          ((value q (a t.2.1)*value q (b t.2.2) -
            value q (a t.2.2)*value q (b t.2.1))*f t.1) +
        value q (c t.2.1) * (f t.1 *
          (value q (a t.2.2)*value q (b t.1) - value q (a t.1)*value q (b t.2.2))) +
        value q (c t.2.2) * (f t.1 *
          (value q (a t.1)*value q (b t.2.1) - value q (a t.2.1)*value q (b t.1))) := by ring
    _ = _ := by rw [← e,← g]; ring

theorem killed (hq : IsPrimitiveRoot q 22) (sep : Separate t)
    (off : Off t f) (nx : f t.1 ≠ 0) (one : act q f a = 0) (two : act q f b = 0)
    {c : Form} (h : act q f c = 0) : flat (volume t a b c) := by
  apply (First.value_zero hq _).mp
  apply mul_left_cancel₀ nx
  rw [scale_volume hq sep off one two,h,mul_zero,mul_zero]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Probe
end
