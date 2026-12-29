module

public import RFT31JointEncoder
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.JointNine

open RigidTrace

theorem column_sum (w : Word) (d : Phase) :
    column w d = ∑ j : Time, if w j = d then (1 : ℤ) else 0 :=
  on_times (fun j => if w j = d then 1 else 0)

theorem column_bounds (w : Word) (d : Phase) : 0 ≤ column w d ∧ column w d ≤ 26 := by
  rw [column_sum]
  constructor
  · exact Finset.sum_nonneg fun j _ => by split <;> norm_num
  · calc
      _ ≤ ∑ _j : Time, (1 : ℤ) := Finset.sum_le_sum fun j _ => by split <;> norm_num
      _ = 26 := by simp [ZMod.card]

private theorem sum_bounds {a b : ℤ} (ha : 0 ≤ a ∧ a ≤ 26) (hb : 0 ≤ b ∧ b ≤ 26)
    (d : Phase) :
    0 ≤ a + b + (if d = 0 then 2 else 0) ∧ a + b + (if d = 0 then 2 else 0) ≤ 54 := by
  split <;> omega

theorem bounded (x : Pair) (h : Time) (d : Phase) :
    0 ≤ cells x h d ∧ cells x h d ≤ 54 := by
  have ha := column_bounds (difference (x false) h) d
  have hb := column_bounds (difference (x true) h) d
  exact sum_bounds ha hb d

theorem by_digit (w : Word) :
    radix w = ∑ d : Phase, column w d * (64 : ℤ) ^ d.val := by
  have h : radix w = ∑ j : Time, (64 : ℤ) ^ (w j).val :=
    on_times (fun j => (64 : ℤ) ^ (w j).val)
  simp only [h, column_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem encoded (x : Pair) (h : Time) :
    packed x h = ∑ d : Phase, cells x h d * (64 : ℤ) ^ d.val := by
  rw [packed, by_digit, by_digit]
  simp [cells, add_mul, Finset.sum_add_distrib, ite_mul]

theorem cell_eval (x : Pair) (h : Time) (ξ : ℂ) :
    autocorrelation (x false) ξ h + autocorrelation (x true) ξ h + 2 =
      ∑ d : Phase, (cells x h d : ℂ) * ξ ^ d.val := by
  have hcast (d : Phase) : ((if d = 0 then 2 else 0 : ℤ) : ℂ) =
      (if d = 0 then 2 else 0 : ℂ) := by split <;> norm_num
  change (∑ j : Time, ξ ^ (difference (x false) h j).val) +
    (∑ j : Time, ξ ^ (difference (x true) h j).val) + 2 = _
  rw [plain, plain]
  simp only [cells, column, Int.cast_add, hcast, add_mul, Finset.sum_add_distrib]
  simp [ite_mul]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.JointNine
