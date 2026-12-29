module

import Cyc22EraseLiveLabels
public import Cyc22EraseFlatHistogram

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo.Flat
open scoped BigOperators Classical

variable {q : ℂ} {M : Finset K11} {l m : K11}

/-- Sum of squares over the selected keys in the flat case. -/
@[expose] def square (M : Finset K11) := ∑ x ∈ M, x^2

theorem second_value (mean : ∑ x ∈ M, x = 0) (a b : K11) :
    (∑ t, (histogram M a b t : K11) * t^2) =
      (M.card : K11) * (a^2+b^2) * square M := by
  have row (x : K11) : (∑ y ∈ M, (a*x+b*y)^2) =
      (M.card : K11) * (a^2*x^2) + b^2*square M := by
    calc
      _ = ∑ y ∈ M, (a^2*x^2 + (2*a*b*x)*y + b^2*y^2) := by
        refine Finset.sum_congr rfl ?_
        intro y _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
          nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, mean, mul_zero, add_zero, square]
  rw [hist_value M a b (fun t => t^2), Finset.sum_congr rfl (fun x (_ : x ∈ M) => row x),
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    ← Finset.mul_sum, square]
  ring

theorem centred_square (hq : IsPrimitiveRoot q 22)
    (lo : 3 ≤ M.card) (hi : M.card ≤ 5)
    (mean : ∑ x ∈ M, x = 0) (ne : l ≠ m)
    (cross : freq q M (-l) * freq q M (1-m) = freq q M (-m) * freq q M (1-l)) :
    square M = 0 := by
  have nz : (M.card : K11) ≠ 0 := by
    have alt : M.card = 3 ∨ M.card = 4 ∨ M.card = 5 := three_to_five lo hi
    rcases alt with h|h|h <;> rw [h] <;> decide
  have digit := hist_identity hq cross
  have eqn : (∑ t, (histogram M (-l) (1-m) t : K11) * t^2) =
      ∑ t, (histogram M (-m) (1-l) t : K11) * t^2 :=
    Finset.sum_congr rfl (fun t _ => by rw [digit t])
  rw [second_value mean, second_value mean] at eqn
  apply cancel_scalar (l-m) _ (sub_ne_zero.mpr ne)
  apply cancel_scalar (M.card : K11) _ nz
  apply cancel_scalar 2 _ (by decide)
  calc
    _ = ((M.card : K11)*((-l)^2+(1-m)^2)*square M) -
        ((M.card : K11)*((-m)^2+(1-l)^2)*square M) := by ring
    _ = 0 := sub_eq_zero.mpr eqn

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo.Flat
end
