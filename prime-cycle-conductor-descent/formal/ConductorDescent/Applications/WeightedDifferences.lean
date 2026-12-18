module

public import ConductorDescent.Applications.CycleOccurrences

/-!
# Weighted differences on a completed row

Count a quotient by summing the differences of positions of its
endpoints. Separate these two sums. Each fixed endpoint receives a
coefficient equal to the multiplicity of a letter. When the completed
row splits into pentagons, the result is constant on each fifth-power label.
-/

public section

namespace ConductorDescent

variable {ι M : Type*} [Fintype ι] [AddCommGroup M]

/-- Sum the differences of positions of all ordered pairs with the
given quotient. The product form also applies before imposing norms. -/
@[expose]
noncomputable def weightedDifferences (W : ι → ℂ) (p : ι → M) (z : ℂ) : M :=
  ∑ i, ∑ j, if W i = z * W j then p i - p j else 0

private theorem occurrences_smul (W : ι → ℂ) (z : ℂ) (x : M) :
    (∑ i, if W i = z then x else 0) = occurrences W z • x := by
  rw [← Finset.sum_filter, Finset.sum_const, occurrences]

private theorem difference_expansion (W : ι → ℂ) (p : ι → M) {z : ℂ} (hz : z ≠ 0) :
    weightedDifferences W p z =
      (∑ i, occurrences W (W i / z) • p i) - ∑ j, occurrences W (z * W j) • p j := by
  have he (i j : ι) :
      (if W i = z * W j then p i - p j else 0) =
      (if W j = W i / z then p i else 0) - (if W i = z * W j then p j else 0) := by
    have hc : W j = W i / z ↔ W i = z * W j := by rw [eq_div_iff hz, mul_comm, eq_comm]
    simp only [hc]
    split <;> simp
  unfold weightedDifferences
  simp_rw [he, Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => occurrences_smul _ _ _
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => occurrences_smul _ _ _

/-- Replacing the quotient by another letter with the same fifth power
preserves the total difference of positions on a list of pentagons. -/
theorem weighted_differences_eq {r : ℕ} {W : ι → ℂ} (hw : SplitsIntoCycles r 5 W)
    (p : ι → M) {z w : ℂ} (hz : z ≠ 0) (hw' : w ≠ 0) (he : z ^ 5 = w ^ 5) :
    weightedDifferences W p z = weightedDifferences W p w := by
  rw [difference_expansion W p hz, difference_expansion W p hw']
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [same_fifth_count hw (z := W i / z) (w := W i / w) (by rw [div_pow, div_pow, he])]
  · apply Finset.sum_congr rfl
    intro j _
    rw [same_fifth_count hw (z := z * W j) (w := w * W j) (by rw [mul_pow, mul_pow, he])]

end ConductorDescent
