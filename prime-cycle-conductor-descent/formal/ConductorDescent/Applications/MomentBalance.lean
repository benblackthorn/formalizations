module

public import ConductorDescent.Applications.SiteMoments
public import ConductorDescent.Applications.SplitPairs

/-!
# Moment balance within a nonidentity label

The pooled product counts agree on each fifth-power label at nonzero
lags. Subtracting their position-weighted sum from the corresponding
sum on the completed rows leaves only the moments of individual letters.
-/

public section

namespace ConductorDescent

/-- No correction contributes to the count of a nonidentity letter. -/
theorem completed_occurrences {ι : Type*} [Fintype ι] (W : ι → ℂ)
    {z : ℂ} (hz : z ≠ 1) : occurrences (completedRow W) z = occurrences W z := by
  rw [occurrences_sum, Fintype.sum_option, occurrences_sum]
  change (if 1 = z then 1 else 0) + (∑ i, if W i = z then 1 else 0) = _
  rw [ite_eq_right (Ne.symm hz), zero_add]

variable {n r : ℕ} [NeZero n] {A B : CyclicTime n → ℂ}

private theorem corrected_products (A B : CyclicTime n → ℂ)
    (t : CyclicTime n) {z : ℂ} (hz : z ≠ 1) :
    occurrences (correctedList A B t) z = productCount A t z + productCount B t z := by
  rw [occurrences_sum, Fintype.sum_sum_type]
  let X (W : CyclicTime n → ℂ) := completedRow (fun i => W i * star (W (i * t)))
  change (∑ x, if X A x = z then 1 else 0) + (∑ x, if X B x = z then 1 else 0) = _
  rw [← occurrences_sum, ← occurrences_sum, completed_occurrences _ hz,
    completed_occurrences _ hz]
  rfl

private theorem physical_sum (hp : SplitPair r A B) {z w : ℂ} (hz : z ≠ 1) (hw : w ≠ 1)
    (he : z ^ 5 = w ^ 5) :
    weightedDifferences A Multiplicative.toAdd z + weightedDifferences B Multiplicative.toAdd z =
      weightedDifferences A Multiplicative.toAdd w +
        weightedDifferences B Multiplicative.toAdd w := by
  rw [physical_difference hp.1, physical_difference hp.2.1, physical_difference hp.1,
    physical_difference hp.2.1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : t = 1
  · subst t
    simp
  have hh := same_fifth_count (hp.2.2.2.2 t ht) he
  rw [corrected_products A B t hz, corrected_products A B t hw] at hh
  rw [← add_smul, ← add_smul, hh]

/-- Sum the two position moments with opposite signs on the inverse letter. -/
@[expose]
noncomputable def signedMoment (A B : CyclicTime n → ℂ) (z : ℂ) : ZMod n :=
  siteMoment A z - siteMoment A z⁻¹ + (siteMoment B z - siteMoment B z⁻¹)

/-- The signed moment of a nonidentity label is independent of the chosen
fifth root of the label. -/
theorem SplitPair.moment_balance (hp : SplitPair r A B)
    {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (hg : z ^ 5 ≠ 1) (he : z ^ 5 = w ^ 5) :
    signedMoment A B z = signedMoment A B w := by
  have h₁ : z ≠ 1 := fun h => hg (by rw [h, one_pow])
  have h₂ : w ≠ 1 := fun h => hg (by rw [he, h, one_pow])
  let p (i : Option (CyclicTime n)) := i.elim 0 Multiplicative.toAdd
  have hA := weighted_differences_eq hp.2.2.1 p hz hw he
  have hB := weighted_differences_eq hp.2.2.2.1 p hz hw he
  have h := congrArg₂ (· + ·) hA hB
  unfold p at h
  rw [completed_difference A hz, completed_difference B hz, completed_difference A hw,
    completed_difference B hw, add_add_add_comm, physical_sum hp h₁ h₂ he] at h
  exact add_right_cancel (h.trans (add_add_add_comm _ _ _ _))

end ConductorDescent
