module

public import Cyc22EraseLiveFold

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
open scoped BigOperators Classical

/-- Sum of the quadratic weights x times one minus x. -/
@[expose] def moment (M : Finset K11) := ∑ x ∈ M, x * (1-x)

theorem square_digit (M : Finset K11) (y : K11) :
    (∑ t, (signed M y t : K11) * t^2) = -2*y*moment M - ∑ x ∈ M, x^2 := by
  rw [signed_value M y (fun t => t^2), moment, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro x _
  ring

theorem moment_zero {M : Finset K11} {l m : K11}
    (ne : l ≠ m) (h : Tickets M l m) : moment M = 0 := by
  have eqn : (∑ t, (signed M l t : K11)*t^2) = ∑ t, (signed M m t : K11)*t^2 :=
    Finset.sum_congr rfl (fun t _ => by rw [h.1 t])
  rw [square_digit, square_digit] at eqn
  apply cancel_scalar (l-m) _ (sub_ne_zero.mpr ne)
  apply cancel_scalar (-2) _ (by decide)
  calc
    _ = (-2*l*moment M - ∑ x ∈ M, x^2) - (-2*m*moment M - ∑ x ∈ M, x^2) := by ring
    _ = 0 := sub_eq_zero.mpr eqn

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
end
