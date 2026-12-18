module

public import ConductorDescent.Applications.TimeCharacter
public import ConductorDescent.Applications.BinaryOverlap
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Inverting a line-count transform

At each frequency the transform factors into the two indicator
transforms and a scalar for the translation. Summing over all
frequencies recovers twenty-nine times the intersection count.
-/

public section

namespace ConductorDescent.BinaryOverlap

variable {K : Type*} [Field K] {ω : K} {S : Finset (ZMod 29)}

private theorem factorization (hω : IsPrimitiveRoot ω 29) (r b j : ZMod 29)
    (S : Finset (ZMod 29)) :
    (∑ p ∈ S ×ˢ S, χ ω (j * (p.1 - r * p.2 - b))) =
      (∑ x ∈ S, χ ω (j * x)) * (∑ y ∈ S, χ ω (-r * j * y)) * χ ω (-(j * b)) := by
  rw [Finset.sum_product, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← char_add hω, ← char_add hω]
  congr 1
  rw [mul_sub, mul_sub, ← mul_assoc j r, mul_comm j r, neg_mul, neg_mul,
    sub_eq_add_neg, sub_eq_add_neg]

theorem transform_inversion (hω : IsPrimitiveRoot ω 29)
    (q : ZMod 29 × ZMod 29)
    (h : ∀ j, (∑ x ∈ S, χ ω (j * x)) * (∑ y ∈ S, χ ω (-q.1 * j * y)) = 0) :
    ((line S q).card : K) * ↑(29 : ℕ) = 0 := by
  have hh : ∑ j : ZMod 29, ∑ p ∈ S ×ˢ S, χ ω (j * (p.1 - q.1 * p.2 - q.2)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [factorization hω, h, zero_mul]
  rw [Finset.sum_comm] at hh
  simp_rw [orthogonal hω, sub_eq_zero] at hh
  rw [line, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  exact hh

end ConductorDescent.BinaryOverlap
