module

public import ConductorDescent.Applications.PoolCounts
public import ConductorDescent.Applications.SignedLabels
import ConductorDescent.Applications.IsolatedLabel

/-!
# At least ten sites per occupied label up to inversion

The identity label comes with both corrections. For any other occupied
label, either the label occurs in at least two pentagons or its
distinct inverse occurs by the position moment obstruction.
-/

public section

namespace ConductorDescent

variable {ι : Type*} [Fintype ι]

private theorem oriented_le (W : ι → ℂ) (z : ℂ) :
    occurrences W z ≤ occurrences (orientedLabel ∘ W) (orientedLabel z) := by
  unfold occurrences
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg orientedLabel
    (Finset.mem_filter.mp hx).2⟩

private theorem oriented_add (W : ι → ℂ) {z : ℂ} (hz : z ≠ z⁻¹) :
    occurrences W z + occurrences W z⁻¹ ≤
    occurrences (orientedLabel ∘ W) (orientedLabel z) := by
  rw [occurrences_sum, occurrences_sum, occurrences_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Function.comp_apply]
  by_cases he : W x = z
  · simp [he, hz]
  by_cases hf : W x = z⁻¹
  · simp [hf, Ne.symm hz, oriented_inv]
  · simp only [ite_eq_right he, ite_eq_right hf, zero_add, Nat.zero_le]

variable {n r : ℕ} [NeZero n] {A B : CyclicTime n → ℂ}

private theorem oriented_nonidentity (hp : SplitPair r A B) {z : ℂ}
    (hz : z ≠ 0) (hg : z ^ 5 ≠ 1) (hc : 0 < occurrences (augmented A B) z) :
    10 ≤ occurrences (fun i => orientedLabel (augmented A B i ^ 5)) (orientedLabel (z ^ 5)) := by
  let W (i) := augmented A B i ^ 5
  by_cases h : occurrences (augmented A B) z = 1
  · have he : z ≠ 1 := fun e => hg (by rw [e, one_pow])
    have hi : z⁻¹ ≠ 1 := mt inv_eq_one.mp he
    obtain ⟨hq, hd⟩ := hp.inverse_label hz hg ((augmented_count A B he).symm.trans h)
    rw [inv_pow] at hd
    rw [← augmented_count A B hi] at hq
    refine le_trans ?_ (oriented_add W hd)
    unfold W
    rw [← inv_pow, hp.augmented_multiplicity, hp.augmented_multiplicity]
    omega
  · refine le_trans ?_ (oriented_le W (z ^ 5))
    unfold W
    rw [hp.augmented_multiplicity]
    omega

/-- Every label modulo inversion uses at least ten occurrences on the
two completed rows. -/
theorem SplitPair.ten_sites (hp : SplitPair r A B)
    (i : Option (CyclicTime n) ⊕ Option (CyclicTime n)) :
    10 ≤ occurrences (fun j => orientedLabel (augmented A B j ^ 5))
      (orientedLabel (augmented A B i ^ 5)) := by
  by_cases hg : augmented A B i ^ 5 = 1
  · rw [hg]
    let W (j) := augmented A B j ^ 5
    refine le_trans ?_ (oriented_le W 1)
    have hc := hp.augmented_multiplicity 1
    rw [one_pow] at hc
    rw [hc]
    have := augmented_ones A B
    omega
  · have hn : ‖augmented A B i‖ = 1 := by
      rcases i with ((_ | x) | (_ | y))
      · exact norm_one
      · exact hp.1 x
      · exact norm_one
      · exact hp.2.1 y
    have hz : augmented A B i ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
    refine oriented_nonidentity hp hz hg ?_
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

end ConductorDescent
