module

public import ConductorDescent.Applications.DigitTimes
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Projected equations as linear forms

Move the projector onto the known height word. A reversed
unknown changes the raised time argument of that coefficient,
so all forms can use the physical order of the unknowns.
-/

public section

namespace ConductorDescent.DigitCheck

open Motion

theorem convolution_switch (f u v : ResidueWord) (t : CyclicTime 29) :
    convolution f (convolution u v) t = convolution u (convolution f v) t := by
  simp only [convolution, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm i⁻¹ j⁻¹, mul_left_comm]

private theorem orientation (u f : ResidueWord) (b : Bool) (t : CyclicTime 29) :
    convolution (orient b u) f t =
      ∑ i, (if b then f (i * t) else f (i⁻¹ * t)) * u i := by
  cases b
  · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [convolution, ← Equiv.sum_comp (Equiv.inv (CyclicTime 29))
    (fun i => orient true u i * f (i⁻¹ * t))]
  simp only [orient, ite_true, backward, Equiv.inv_apply, inv_inv]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem projected_form (U V : Heights) (u v : ResidueWord) (a b : Bool) (t : CyclicTime 29) :
    convolution (projector a) (discrepancy U V u v b) t =
      (∑ i, (if b then convolution (projector a) (reduction V) (i * t)
        else convolution (projector a) (reduction V) (i⁻¹ * t)) * u i) +
      ∑ i, -convolution (projector a) (orient b (reduction U)) (i⁻¹ * t) * v i := by
  have sub (f g h : ResidueWord) :
      convolution f (g - h) t = convolution f g t - convolution f h t := by
    simp only [convolution, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [discrepancy, sub, convolution_switch, convolution_switch (projector a), orientation]
  simp only [neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  refine congrArg (_ + ·) (congrArg Neg.neg ?_)
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem convolution_comm (f g : ResidueWord) (t : CyclicTime 29) :
    convolution f g t = convolution g f t := by
  let e := (Equiv.inv (CyclicTime 29)).trans (Equiv.mulRight t)
  rw [convolution, convolution, ← e.sum_comp (fun i => g i * f (i⁻¹ * t))]
  refine Finset.sum_congr rfl fun i _ => ?_
  change f i * g (i⁻¹ * t) = g (i⁻¹ * t) * f ((i⁻¹ * t)⁻¹ * t)
  rw [mul_inv, inv_inv, inv_mul_cancel_right, mul_comm]

end ConductorDescent.DigitCheck
