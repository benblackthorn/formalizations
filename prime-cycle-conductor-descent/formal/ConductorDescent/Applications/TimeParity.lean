module

public import ConductorDescent.Statements.CyclicPairs

/-!
# The order-two time character at length 24

Its sum vanishes, its square is one at every site, and its value
on an inverse is unchanged.
-/

public section

namespace ConductorDescent

/-- The sign of a time position, starting with positive at zero. -/
@[expose]
def timeParity (x : CyclicTime 24) : ℤ :=
  if x.toAdd.val % 2 = 0 then 1 else -1

theorem parity_unit (x : CyclicTime 24) : timeParity x * timeParity x = 1 := by
  unfold timeParity
  split <;> norm_num

theorem parity_one : timeParity 1 = 1 := by decide

theorem parity_mul (x y : CyclicTime 24) :
    timeParity (x * y) = timeParity x * timeParity y := by
  revert x y
  decide +kernel

theorem parity_inv (x : CyclicTime 24) : timeParity x⁻¹ = timeParity x := by
  calc
    timeParity x⁻¹ = timeParity x⁻¹ * (timeParity x * timeParity x) := by
      rw [parity_unit, mul_one]
    _ = timeParity x := by rw [← mul_assoc, ← parity_mul, inv_mul_cancel, parity_one, one_mul]

theorem parity_sum : (∑ x : CyclicTime 24, timeParity x) = 0 := by
  let i : CyclicTime 24 := Multiplicative.ofAdd 1
  have h := Equiv.sum_comp (Equiv.mulLeft i) timeParity
  simp only [Equiv.coe_mulLeft, parity_mul, show timeParity i = -1 by decide,
    neg_one_mul, Finset.sum_neg_distrib] at h
  omega

end ConductorDescent
