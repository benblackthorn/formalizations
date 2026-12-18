module

public import ConductorDescent.Applications.SignedMultiplicity

/-!
# Counting labels up to inversion

Ten sites per class leave at most `r` classes in the two completed
rows. One class contains the two corrections.
-/

public section

namespace ConductorDescent

variable {n r : ℕ} [NeZero n] {A B : CyclicTime n → ℂ}

/-- If the number of classes is maximal, each has exactly ten occurrences. -/
theorem SplitPair.label_estimate (hp : SplitPair r A B) (hn : n + 1 = r * 5) :
    let T := (labels A ∪ labels B).image orientedLabel
    (T.erase 1).card ≤ r - 1 ∧
    ((T.erase 1).card = r - 1 → 1 < r → ∀ z ∈ T,
      occurrences (fun i => orientedLabel (augmented A B i ^ 5)) z = 10) := by
  let ι := Option (CyclicTime n) ⊕ Option (CyclicTime n)
  let W (i : ι) := orientedLabel (augmented A B i ^ 5)
  let T := Finset.univ.image W
  have ht : (labels A ∪ labels B).image orientedLabel = T := by
    rw [labels_augmented, Finset.image_image]
    rfl
  have h₁ : 1 ∈ T := by
    rw [← ht]
    exact Finset.mem_image.mpr ⟨1, Finset.mem_union_left _ (one_label A), oriented_one⟩
  have hm : Set.MapsTo W ↑(Finset.univ : Finset ι) ↑T :=
    fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have he : Fintype.card ι = ∑ z ∈ T, occurrences W z := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise hm
  have hg : Fintype.card ι = 10 * r := by
    simp only [ι, Fintype.card_sum, Fintype.card_option, CyclicTime,
      Fintype.card_multiplicative, ZMod.card]
    omega
  have hm' (z : ℂ) (hz : z ∈ T) : 10 ≤ occurrences W z := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact hp.ten_sites i
  have hle : (∑ _z ∈ T, 10 : ℕ) ≤ ∑ z ∈ T, occurrences W z := Finset.sum_le_sum hm'
  rw [Finset.sum_const, smul_eq_mul, ← he, hg] at hle
  dsimp only
  rw [ht, Finset.card_erase_of_mem h₁]
  refine ⟨by omega, fun hs hr z hz => ?_⟩
  change occurrences W z = 10
  by_contra h
  have hlt : (∑ _z ∈ T, 10 : ℕ) < ∑ z ∈ T, occurrences W z :=
    Finset.sum_lt_sum hm' ⟨z, hz, lt_of_le_of_ne (hm' z hz) (Ne.symm h)⟩
  rw [Finset.sum_const, smul_eq_mul, ← he, hg] at hlt
  omega

/-- At most `r - 1` nonidentity labels remain after taking inverse pairs. -/
theorem SplitPair.label_bound (hp : SplitPair r A B) (hn : n + 1 = r * 5) :
    (((labels A ∪ labels B).image orientedLabel).erase 1).card ≤ r - 1 :=
  (hp.label_estimate hn).1

/-- One common power no larger than `4 ^ (r - 1)` admits short arguments
on the entire label set of a cyclic split pair. -/
theorem SplitPair.cyclic_short_angles (hp : SplitPair r A B) (hn : n + 1 = r * 5) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 4 ^ (r - 1) ∧
      ∃ h : ℂ → ℝ, ShortAngles (labels A ∪ labels B) d h :=
  oriented_short_angles (hp.label_bound hn)

end ConductorDescent
