module

public import Cyc22SquareKeelLowerBound

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Remainder after removing the line through the first two nodes,
cleared of its one possible denominator. -/
@[expose] def secant (F : Key → Key) (a b z : Key) :=
  (b-a)*F z + (a-z)*F b + (z-b)*F a

/-- Vanishing of the weighted sum over the selected key set. -/
@[expose] def quiet (N : Finset Key) (v F : Key → Key) : Prop :=
  (∑ z∈N, v z*F z)=0

theorem quiet_secant {N : Finset Key} {v F : Key → Key} {s : ℕ}
    (ord : 2≤s) (k : ∀ i : ℕ, i<s → moments N v i=0)
    (e : quiet N v F) (a b : Key) : quiet N v (secant F a b) := by
  have hz : (∑ z∈N, v z)=0 := by
    simpa only [moments,Cyc22.Shared93.Dual.moment,pow_zero,mul_one] using k 0 (by omega)
  have ho : (∑ z∈N, v z*z)=0 := by
    simpa only [moments,Cyc22.Shared93.Dual.moment,pow_one] using k 1 (by omega)
  unfold quiet at e ⊢
  calc
    _ = (b-a)*(∑ z∈N,v z*F z) + (a*F b-b*F a)*(∑ z∈N,v z) +
          (F a-F b)*(∑ z∈N,v z*z) := by
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      unfold secant
      ring
    _ = 0 := by rw [e,hz,ho,mul_zero,mul_zero,mul_zero,add_zero,add_zero]

end Keel

end Regular

end Grading

end Cyc22.Rect
