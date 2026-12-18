module

public import ConductorDescent.Applications.ArcScalar

/-!
# Subtracting opposite columns

Project onto a frequency that changes sign between opposite
columns. The corresponding charge differences can be written
entirely in terms of the child differences, with the diagonal
correction at zero.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Grid

variable {m : ℕ}

/-- Difference of the two child counts above a given column. -/
@[expose]
def signal (F : Frame 5 (2*m)) (j : ZMod (2*m)) (d : Digit 5) : ℤ :=
  (F j d : ℤ) - F (j+m) d

private theorem opposite (a : ZMod (2*m)) : a+m+m = a := by
  rw [add_assoc, ← Nat.cast_add, ← two_mul, ZMod.natCast_self, add_zero]

theorem flipped (F : Frame 5 (2*m)) (j : ZMod (2*m)) :
    signal F (j+m) = -signal F j := by
  funext d
  rw [Pi.neg_apply, signal, signal, opposite]
  omega

variable [NeZero m]

private theorem split_edge (F : Frame 5 (2*m)) (k : ZMod (2*m)) (d : Digit 5) :
    (edge F k d : ℤ) =
      ∑ j ∈ Finset.range m, ∑ x,
        ((F j x : ℤ) * F (j-k) (x-d) + (F (j+m) x : ℤ) * F (j+m-k) (x-d)) := by
  rw [edge, cyclic_sum, show Finset.range (2*m) = Finset.range (m+m) from
    congrArg Finset.range (two_mul m), Finset.sum_range_add]
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [add_comm (m : ZMod (2*m))]

theorem edge_diff (F : Frame 5 (2*m)) (k : ZMod (2*m)) (d : Digit 5) :
    (edge F k d : ℤ) - edge F (k+m) d =
      ∑ j ∈ Finset.range m, Parity.corr (signal F j) (signal F (j-k)) d := by
  rw [split_edge, split_edge, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib, Parity.corr]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hs (i : ZMod (2*m)) : i-(k+m) = i-k+m := by
    apply add_right_cancel (b := (m : ZMod (2*m)))
    rw [opposite]
    abel
  simp only [signal, hs, show (j : ZMod (2*m))+m-k = j-k+m by abel, opposite]
  ring

theorem at_origin (F : Frame 5 (2*m)) (d : Digit 5) :
    charge F 0 d - charge F m d =
      (∑ j ∈ Finset.range m, Parity.corr (signal F j) (signal F j) d) - 25*mark d := by
  have hm : (m : ZMod (2*m)) ≠ 0 := by
    have h := NeZero.pos m
    exact fun he => (show m ≠ 0 by omega) <| by
      simpa [ZMod.val_natCast_of_lt (show m < 2*m by omega)] using congrArg ZMod.val he
  have hh := edge_diff F 0 d
  simp only [zero_add, sub_zero] at hh
  rw [← hh, charge, charge]
  simp only [mark, ite_true, ite_eq_right hm, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero,
    zero_mul]
  ring

end ConductorDescent.Pentagon.Quarter
