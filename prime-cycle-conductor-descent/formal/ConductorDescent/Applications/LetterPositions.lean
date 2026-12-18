module

public import ConductorDescent.Applications.MomentBalance

/-!
# Recovering a letter from one occurrence

If a letter occurs only once across the two rows, all the letters with
the same nonidentity fifth power also occur once, on the same row.
Their moments record their positions and therefore distinguish them.
-/

public section

namespace ConductorDescent

variable {n r : ℕ} [NeZero n] {A B : CyclicTime n → ℂ} {z w : ℂ}

private theorem no_occurrence {W : CyclicTime n → ℂ} (h : occurrences W z = 0) :
    siteMoment W z = 0 := by
  unfold occurrences at h
  rw [siteMoment, ← Finset.sum_filter, Finset.card_eq_zero.mp h, Finset.sum_empty]

private theorem one_occurrence {W : CyclicTime n → ℂ} (h : occurrences W z = 1) :
    W (Multiplicative.ofAdd (siteMoment W z)) = z := by
  unfold occurrences at h
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
  have hm : i ∈ (Finset.univ.filter fun x => W x = z) := by
    rw [hi]
    exact Finset.mem_singleton_self _
  rw [siteMoment, ← Finset.sum_filter, hi, Finset.sum_singleton]
  exact (Finset.mem_filter.mp hm).2

/-- Counts across the two physical rows. -/
@[expose]
noncomputable def pairCount (A B : CyclicTime n → ℂ) (z : ℂ) : ℕ :=
  occurrences A z + occurrences B z

/-- Sum of positions across the two physical rows. -/
@[expose]
noncomputable def pairMoment (A B : CyclicTime n → ℂ) (z : ℂ) : ZMod n :=
  siteMoment A z + siteMoment B z

/-- A letter absent from both rows has zero position moment. -/
theorem pair_moment_zero (hz : pairCount A B z = 0) : pairMoment A B z = 0 := by
  unfold pairCount at hz
  rw [pairMoment, no_occurrence (show occurrences A z = 0 by omega),
    no_occurrence (show occurrences B z = 0 by omega), add_zero]

/-- Express the signed moment as the difference of two pooled moments. -/
theorem signed_moment_eq (A B : CyclicTime n → ℂ) (z : ℂ) :
    signedMoment A B z = pairMoment A B z - pairMoment A B z⁻¹ := by
  rw [signedMoment, sub_add_sub_comm]
  rfl

private theorem same_row_count {W : CyclicTime n → ℂ}
    (h : SplitsIntoCycles r 5 (completedRow W)) (hg : z ^ 5 ≠ 1) (he : z ^ 5 = w ^ 5) :
    occurrences W z = occurrences W w := by
  have h₁ : z ≠ 1 := fun h => hg (by rw [h, one_pow])
  have h₂ : w ≠ 1 := fun h => hg (by rw [he, h, one_pow])
  rw [← completed_occurrences W h₁, ← completed_occurrences W h₂]
  exact same_fifth_count h he

/-- The pooled count is constant among letters with the same nonidentity fifth power. -/
theorem SplitPair.same_count (hp : SplitPair r A B) (hg : z ^ 5 ≠ 1) (he : z ^ 5 = w ^ 5) :
    pairCount A B z = pairCount A B w := by
  rw [pairCount, pairCount, same_row_count hp.2.2.1 hg he, same_row_count hp.2.2.2.1 hg he]

/-- The position moment is injective on a nonidentity label of multiplicity one. -/
theorem SplitPair.moment_injective (hp : SplitPair r A B) (hg : z ^ 5 ≠ 1)
    (hc : pairCount A B z = 1) (he : z ^ 5 = w ^ 5)
    (hm : pairMoment A B z = pairMoment A B w) : z = w := by
  have hA := same_row_count hp.2.2.1 hg he
  have hB := same_row_count hp.2.2.2.1 hg he
  unfold pairCount at hc
  unfold pairMoment at hm
  by_cases ha : occurrences A z = 0
  · rw [no_occurrence ha, no_occurrence (hA.symm.trans ha), zero_add, zero_add] at hm
    have hx := one_occurrence (show occurrences B z = 1 by omega)
    rw [hm] at hx
    exact hx.symm.trans (one_occurrence (show occurrences B w = 1 by omega))
  · have hb : occurrences B z = 0 := by omega
    rw [no_occurrence hb, no_occurrence (hB.symm.trans hb), add_zero, add_zero] at hm
    have hx := one_occurrence (show occurrences A z = 1 by omega)
    rw [hm] at hx
    exact hx.symm.trans (one_occurrence (show occurrences A w = 1 by omega))

end ConductorDescent
