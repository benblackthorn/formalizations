module

public import Cyc22GapThreePeriods
public import Cyc22Shared93Spanning

public section

open scoped BigOperators

namespace Cyc22.GapThree

open Shared93 Shared93.Dual
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

variable {q : ℂ}

theorem frequency_move (hq : IsPrimitiveRoot q 22) (x z t : Key) :
    W q (x*t) * W q (-z*t) = W q ((x-z)*t) := by
  rw [← W_add hq,sub_eq_add_neg,add_mul]

theorem inverse_at (hq : IsPrimitiveRoot q 22) (X : Finset Key)
    (u : Key → ℂ) (z : Key) :
    (∑ t : Key, packet q X u t * W q (-z*t)) =
      if z ∈ X then u z * 11 else 0 := by
  calc
    _ = ∑ x ∈ X, ∑ t : Key, (u x * W q (x*t)) * W q (-z*t) := by
      simp only [packet,Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = ∑ x ∈ X, if x=z then u x * 11 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [mul_assoc,frequency_move hq]
      rw [← Finset.mul_sum,cyclic_sum hq]
      simp only [sub_eq_zero,mul_ite,mul_zero]
    _ = _ := by simp

theorem inverse_missing (hq : IsPrimitiveRoot q 22) {X : Finset Key}
    {z : Key} (miss : z ∉ X) (u : Key → ℂ) :
    (∑ t : Key, packet q X u t * W q (-z*t)) = 0 := by
  rw [inverse_at hq,ite_eq_right miss]

end Cyc22.GapThree
