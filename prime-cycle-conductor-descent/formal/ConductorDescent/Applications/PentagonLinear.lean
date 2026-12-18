module

public import ConductorDescent.Applications.PentagonWeighted
public import ConductorDescent.Applications.PentagonFields
import ConductorDescent.Applications.PentagonRanges

/-!
# Linear forms on short fields

Replace each field by its separate binary digits. A bit in
place j receives the coefficient of the field multiplied by
two to the j.
-/

public section

namespace ConductorDescent.Pentagon.Binary

open OddCatalog Nineteen.SignedKeys


/-- Weight of one bit within a sequence of w-place input fields. -/
@[expose]
def bitWeight (w : ℕ) (g : Bits) : Bits := fun a => g (a/w) * 2^(a%w)

/-- Column arithmetic for a linear form on m short fields. -/
@[expose]
def linearForm (w : ℕ) (f : ℕ → Bits) (g : Bits) (m : ℕ) :=
  weighted (fields w f) (bitWeight w g) (m*w)

variable {i n w m : ℕ}

private theorem single (x : Bits) (w i c : ℕ) :
    (∑ j ∈ Finset.range w, if (x j).testBit i then c * 2^j else 0) =
      value x w i * c := by
  induction w with
  | zero => simp [value, rank]
  | succ w ih =>
    rw [Finset.sum_range_succ, ih, read_next, Nat.add_mul, digit]
    split <;> simp [Nat.mul_comm]

private theorem expanded (hw : 0 < w) (f : ℕ → Bits) (g : Bits) (m i : ℕ) :
    (∑ a ∈ Finset.range (m*w),
      if (fields w f a).testBit i then bitWeight w g a else 0) =
        ∑ j ∈ Finset.range m, value (f j) w i * g j := by
  rw [Grid.segments]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← single]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [fields, small_eq, bitWeight, Nat.mul_comm j w, Nat.mul_add_div hw,
    Nat.div_eq_of_lt (Finset.mem_range.mp ha), Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp ha)]

theorem read_linearForm (hi : i < width) (hw : 0 < w) (f : ℕ → Bits) (g : Bits)
    (hg : ∀ j < m, g j * 2^w ≤ 2^n)
    (ht : (∑ j ∈ Finset.range m, value (f j) w i * g j) < 2^n) :
    value (linearForm w f g m) n i = ∑ j ∈ Finset.range m, value (f j) w i * g j := by
  have hb (j : ℕ) (hj : j < m*w) : bitWeight w g j < 2^n := by
    rw [bitWeight]
    by_cases hz : g (j/w) = 0
    · rw [hz, Nat.zero_mul]; exact Nat.two_pow_pos _
    have hh : 2^(j%w) < 2^w := Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ hw)
    exact (Nat.mul_lt_mul_of_pos_left hh (Nat.pos_of_ne_zero hz)).trans_le
      (hg _ ((Nat.div_lt_iff_lt_mul hw).mpr hj))
  rw [linearForm, read_weighted hi _ _ _ hb ((expanded hw f g m i).trans_lt ht),
    expanded hw]

end ConductorDescent.Pentagon.Binary
