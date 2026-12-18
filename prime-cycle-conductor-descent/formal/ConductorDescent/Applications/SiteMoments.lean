module

public import ConductorDescent.Applications.WeightedDifferences
public import ConductorDescent.Statements.CyclicPairs
import Mathlib.Analysis.Complex.Basic

/-!
# Time moments of letters and lags

Removing the correction from a completed row changes the difference
sum by the first moments of one letter and its inverse. On the physical
row group the pairs of sites by their lag.
-/

public section

namespace ConductorDescent

variable {n : ℕ} [NeZero n]

/-- The sum of the time positions of a letter, computed modulo the length. -/
@[expose]
noncomputable def siteMoment (W : CyclicTime n → ℂ) (z : ℂ) : ZMod n :=
  ∑ x, if W x = z then x.toAdd else 0

/-- On the completed row give the added occurrence position zero. -/
theorem completed_difference (W : CyclicTime n → ℂ) {z : ℂ} (hz : z ≠ 0) :
    weightedDifferences (completedRow W) (fun i => i.elim 0 Multiplicative.toAdd) z =
      siteMoment W z - siteMoment W z⁻¹ + weightedDifferences W Multiplicative.toAdd z := by
  have he (x : CyclicTime n) : 1 = z * W x ↔ W x = z⁻¹ := by
    rw [eq_comm, mul_comm, mul_eq_one_iff_eq_inv₀ hz]
  simp only [weightedDifferences, Fintype.sum_option, completedRow, Option.elim_none,
    Option.elim_some, mul_one, sub_zero, zero_sub, he,
    Finset.sum_add_distrib]
  have hv (x : CyclicTime n) :
      (if W x = z⁻¹ then -x.toAdd else 0) = -(if W x = z⁻¹ then x.toAdd else 0) := by
    split <;> simp
  simp_rw [hv]
  rw [Finset.sum_neg_distrib]
  change ((if 1 = z then 0 else 0) + siteMoment W z) +
    (-siteMoment W z⁻¹ + weightedDifferences W Multiplicative.toAdd z) = _
  rw [ite_self, zero_add, ← add_assoc, sub_eq_add_neg]
  rfl

/-- The multiplicity of a product at a physical right lag. -/
@[expose]
noncomputable def productCount (W : CyclicTime n → ℂ) (t : CyclicTime n) (z : ℂ) : ℕ :=
  occurrences (fun x => W x * star (W (x * t))) z

private theorem product_eq {a b z : ℂ} (hb : ‖b‖ = 1) :
    a = z * b ↔ a * star b = z := by
  have hn : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; exact one_ne_zero)
  rw [Complex.star_def, ← Complex.inv_eq_conj hb, ← div_eq_mul_inv, div_eq_iff hn]

/-- The physical difference sum is the sum of negative right lags,
weighted by the corresponding product counts. -/
theorem physical_difference {W : CyclicTime n → ℂ} (hw : ∀ i, ‖W i‖ = 1) (z : ℂ) :
    weightedDifferences W Multiplicative.toAdd z =
      ∑ t : CyclicTime n, productCount W t z • (-t.toAdd) := by
  have he (i : CyclicTime n) :
      (∑ j, if W i = z * W j then i.toAdd - j.toAdd else 0) =
        ∑ t, if W i * star (W (i * t)) = z then -t.toAdd else 0 := by
    rw [← Equiv.sum_comp (Equiv.mulLeft i)]
    apply Finset.sum_congr rfl
    intro t _
    have ht : (i * t).toAdd = i.toAdd + t.toAdd := rfl
    simp only [Equiv.coe_mulLeft, ht, product_eq (hw _), sub_add_eq_sub_sub, sub_self, zero_sub]
  unfold weightedDifferences
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, productCount, occurrences]

end ConductorDescent
