module

public import ConductorDescent.Applications.TimeParity
public import ConductorDescent.Applications.SiteMoments
import Mathlib.Analysis.Complex.Basic

/-!
# Signed histogram products at length 24

Weight a site by its parity. Summing a right-lag bin against
the same character groups the resulting double sum into products
of the two signed letter counts.
-/

public section

namespace ConductorDescent

/-- Number of even occurrences minus number of odd occurrences. -/
@[expose]
noncomputable def imbalance (W : CyclicTime 24 → ℂ) (z : ℂ) : ℤ :=
  ∑ i, if W i = z then timeParity i else 0

/-- Products of imbalances in a prescribed ratio bin. -/
@[expose]
noncomputable def parityBin (W : CyclicTime 24 → ℂ) (z : ℂ) : ℤ :=
  ∑ u ∈ Finset.univ.image W, imbalance W (z * u) * imbalance W u

private theorem product_test {x y z : ℂ} (hy : ‖y‖ = 1) :
    x * star y = z ↔ x = z * y := by
  have hn : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero)
  rw [Complex.star_def, ← Complex.inv_eq_conj hy, ← div_eq_mul_inv, div_eq_iff hn]

private theorem lag_sum {W : CyclicTime 24 → ℂ} (hw : ∀ i, ‖W i‖ = 1)
    (z : ℂ) (i : CyclicTime 24) :
    (∑ t, if W i * star (W (i * t)) = z then timeParity t else 0) =
    ∑ j, if W i = z * W j then timeParity i * timeParity j else 0 := by
  symm
  rw [← Equiv.sum_comp (Equiv.mulLeft i)]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Equiv.coe_mulLeft, parity_mul, ← mul_assoc, parity_unit, one_mul,
    product_test (hw _)]

theorem parity_lags {W : CyclicTime 24 → ℂ} (hw : ∀ i, ‖W i‖ = 1) (z : ℂ) :
    (∑ t, timeParity t * (productCount W t z : ℤ)) = parityBin W z := by
  have count (t : CyclicTime 24) :
      timeParity t * (productCount W t z : ℤ) =
        ∑ i, if W i * star (W (i * t)) = z then timeParity t else 0 := by
    simp only [productCount, occurrences_sum, Nat.cast_sum, apply_ite Nat.cast,
      Nat.cast_one, Nat.cast_zero, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  simp_rw [count]
  rw [Finset.sum_comm]
  simp_rw [lag_sum hw]
  rw [Finset.sum_comm]
  have hm (i : CyclicTime 24) (_ : i ∈ Finset.univ) :
      W i ∈ Finset.univ.image W := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rw [← Finset.sum_fiberwise_of_maps_to hm, parityBin]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [show imbalance W u = ∑ i ∈ Finset.univ.filter (fun i => W i = u), timeParity i
    from (Finset.sum_filter _ _).symm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [(Finset.mem_filter.mp hi).2, imbalance, Finset.sum_mul, ite_mul, zero_mul]

/-- Unweighted identity bin of the signed histogram. -/
theorem parity_diagonal (W : CyclicTime 24 → ℂ) :
    parityBin W 1 = ∑ u ∈ Finset.univ.image W, imbalance W u ^ 2 := by
  simp only [parityBin, one_mul, sq]

end ConductorDescent
