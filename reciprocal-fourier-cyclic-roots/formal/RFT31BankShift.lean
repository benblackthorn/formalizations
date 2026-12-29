module

public import RFT31BankThirteen
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fin.Basic

public section

noncomputable section

namespace RFT31.CyclotomicBank

/-- Cyclic shift of the coefficient list by one position. -/
def shift (a : Bank) : Bank := fun i => a (i + 1)

private def step : Slot ≃ Slot where
  toFun i := i + 1
  invFun i := i - 1
  left_inv i := add_sub_cancel_right i 1
  right_inv i := sub_add_cancel i 1

private theorem step_pow {y : ℂ} (hy : IsPrimitiveRoot y 13) (i : Slot) :
    y * y ^ i.val = y ^ (i + 1 : Slot).val := by
  rw [← pow_succ', Fin.val_add_eq_ite]
  change y ^ (i.val + 1) =
    y ^ (if 13 ≤ i.val + 1 then i.val + 1 - 13 else i.val + 1)
  split
  · have hi : i.val < 13 := i.isLt
    have e : i.val + 1 = 13 := by omega
    rw [e]
    exact hy.pow_eq_one.trans (pow_zero y).symm
  · rfl

theorem shift_value {y : ℂ} (hy : IsPrimitiveRoot y 13) (a : Bank) :
    y * value y (shift a) = value y a := by
  unfold value shift
  rw [Finset.mul_sum]
  calc
    _ = ∑ i : Slot, a (step i) • y ^ (step i).val := by
      apply Finset.sum_congr rfl
      intro i _
      exact (mul_smul_comm (a (i + 1)) y (y ^ i.val)).trans
        (congrArg (fun z : ℂ => a (i + 1) • z) (step_pow hy i))
    _ = _ := Equiv.sum_comp step (fun i => a i • y ^ i.val)

/-- Coefficient list supported at zero with the prescribed value. -/
@[expose] def spike (c : ℚ) : Bank := fun i => if i = 0 then c else 0

theorem spike_value (y : ℂ) (c : ℚ) :
    value y (spike c) = c • (1 : ℂ) := by
  unfold value
  rw [Finset.sum_eq_single (0 : Slot)]
  · simp [spike]
  · intro i _ hi
    simp [spike, hi]
  · simp

/-- Equality after multiplying by y is a coefficient comparison modulo the
one flat bank, with the subtracted scalar landing at the final slot. -/
theorem shift_compare {y : ℂ} (hy : IsPrimitiveRoot y 13)
    {a b : Bank} {c : ℚ}
    (h : y * value y a = value y b - c • (1 : ℂ)) (i : Slot) :
    a i - (b (i + 1) - spike c (i + 1)) =
      a 0 - (b 1 - spike c 1) := by
  have eq : value y a = value y (shift (fun j => b j - spike c j)) := by
    apply mul_left_cancel₀ (hy.ne_zero (by norm_num))
    rw [shift_value hy, sub_value, spike_value]
    exact h
  exact bank_compare hy eq i

end RFT31.CyclotomicBank
