module

public import Cyc22Shared93Residue

public section

open scoped BigOperators

namespace Cyc22.GapThree

open Shared93
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

variable {q : ℂ}

private def dilation (a : Key) (ha : a ≠ 0) : Key ≃ Key where
  toFun t := a*t
  invFun t := a⁻¹*t
  left_inv t := by simp only [← mul_assoc,inv_mul_cancel₀ ha,one_mul]
  right_inv t := by simp only [← mul_assoc,mul_inv_cancel₀ ha,one_mul]

theorem vanished (hq : IsPrimitiveRoot q 22) {a : Key} (ha : a ≠ 0) :
    (∑ t : Key, W q (a*t)) = 0 :=
  ((dilation a ha).sum_comp (W q)).trans (Jet.period hq)

/-- Literal additive orthogonality for every key, including zero. -/
theorem cyclic_sum (hq : IsPrimitiveRoot q 22) (a : Key) :
    (∑ t : Key, W q (a*t)) = if a=0 then 11 else 0 := by
  by_cases h : a=0
  · subst a
    simp [W_zero,show Fintype.card Key = 11 by decide]
  · rw [ite_eq_right h]
    exact vanished hq h

end Cyc22.GapThree
