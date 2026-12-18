module

public import ConductorDescent.Applications.SignedPairs
public import ConductorDescent.Applications.ColorShapes
import ConductorDescent.Applications.DiagonalPacking
import ConductorDescent.Applications.CycleOccurrences

/-!
# Deducing the row shape from the four occupied classes

The identity class contains the marked slots alone. For any doubled
color every occurrence in its signed class belongs to that row.
Thus the moment identity controls the product of the two signs.
-/

public section

namespace ConductorDescent

variable {A B W : CyclicTime 24 → ℂ}

private theorem ones (hs : SharpPair A B) (hp : SplitPair 5 A B) :
    occurrences A 1 = 0 ∧ occurrences B 1 = 0 := by
  have he := hs.2.1 _ (Finset.mem_image_of_mem _ (Finset.mem_union_left (labels B)
    (one_label A)))
  have hi (u : ℂ) : orientedLabel u = orientedLabel 1 ↔ u = 1 :=
    ⟨fun h => by simpa only [inv_one, or_self] using oriented_equal h,
      fun h => congrArg orientedLabel h⟩
  have hm := hp.augmented_multiplicity 1
  rw [one_pow] at hm
  simp only [occurrences_sum, hi] at he hm
  rw [he, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option] at hm
  change 10 = 5 * (((if (1 : ℂ) = 1 then 1 else 0) + (∑ i, if A i = 1 then 1 else 0)) +
    ((if (1 : ℂ) = 1 then 1 else 0) + (∑ i, if B i = 1 then 1 else 0))) at hm
  simp only [ite_true] at hm
  rw [← occurrences_sum, ← occurrences_sum] at hm
  omega

private theorem marked_count (hp : SplitsIntoCycles 5 5 (completedRow W))
    (ho : occurrences W 1 = 0) : occurrences (fifthWord W) 1 = 4 := by
  have h := physical_label hp 1
  rw [one_pow, ho, ite_eq_left rfl] at h
  omega

private theorem signed_total (hs : SharpPair A B)
    (hp : (A, B) ∈ normalizedPairs 125 (CyclicTime 24)) (hW : W = A ∨ W = B)
    {z : ℂ} (hz : 0 < occurrences W z) (hg : z ^ 5 ≠ 1) :
    occurrences A z + occurrences B z + (occurrences A z⁻¹ + occurrences B z⁻¹) = 2 := by
  apply hs.two_colors hp _ hg
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hz
  rw [← (Finset.mem_filter.mp hi).2]
  rcases hW with rfl | rfl
  · exact Finset.mem_union_left _ (label_mem _ i)
  exact Finset.mem_union_right _ (label_mem _ i)

private theorem double_product (hs : SharpPair A B)
    (hp : (A, B) ∈ normalizedPairs 125 (CyclicTime 24)) (hW : W = A ∨ W = B)
    {z : ℂ} (hz : occurrences W z = 2) (hg : z ^ 5 ≠ 1) :
    parityProduct A z * parityProduct A z⁻¹ * (parityProduct B z * parityProduct B z⁻¹) =
      parityProduct W z := by
  have he := signed_total hs hp hW (by omega : 0 < occurrences W z) hg
  rcases hW with rfl | rfl
  · rw [parity_product_empty (by omega : occurrences W z⁻¹ = 0),
      parity_product_empty (by omega : occurrences B z = 0),
      parity_product_empty (by omega : occurrences B z⁻¹ = 0), one_mul, mul_one, mul_one]
  rw [parity_product_empty (by omega : occurrences W z⁻¹ = 0),
    parity_product_empty (by omega : occurrences A z = 0),
    parity_product_empty (by omega : occurrences A z⁻¹ = 0), one_mul, mul_one, one_mul]

theorem SharpPair.shape (hs : SharpPair A B)
    (hp : (A, B) ∈ normalizedPairs 125 (CyclicTime 24)) (hW : W = A ∨ W = B) :
    ColorShape W := by
  have ht := split_of_normalized (r := 5) (n := 2) (by simp [CyclicTime]) hp
  have ho := ones hs ht
  have h₀ : occurrences W 1 = 0 := by
    rcases hW with rfl | rfl
    · exact ho.1
    exact ho.2
  have hw : SplitsIntoCycles 5 5 (completedRow W) := by
    rcases hW with rfl | rfl
    · exact ht.2.2.1
    exact ht.2.2.2.1
  have hm := marked_count hw h₀
  have h₁ (z : ℂ) (hz : z ^ 5 = 1) : occurrences W z ≤ 1 := by
    have h := physical_label hw z
    rw [hz, hm, ite_eq_left rfl] at h
    omega
  refine ⟨hw, hm, fun z => ?_, fun z w hz he => ?_⟩
  · by_cases hg : z ^ 5 = 1
    · exact (h₁ z hg).trans (by decide)
    by_cases hu : occurrences W z = 0
    · omega
    have h := signed_total hs hp hW (Nat.pos_of_ne_zero hu) hg
    rcases hW with rfl | rfl <;> omega
  have hg : z ^ 5 ≠ 1 := fun h => (by omega : ¬occurrences W z ≤ 1) (h₁ z h)
  have hg' : w ^ 5 ≠ 1 := fun h => hg (he.trans h)
  have he' : occurrences W w = 2 := by
    have hx := physical_label hw z
    have hy := physical_label hw w
    rw [← he] at hy
    rw [ite_eq_right (show z ≠ 1 from fun h => hg (by rw [h, one_pow]))] at hx
    rw [ite_eq_right (show w ≠ 1 from fun h => hg' (by rw [h, one_pow]))] at hy
    omega
  have hn (u : ℂ) (hu : occurrences W u = 2) : u ≠ 0 := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < occurrences W u)
    rw [← (Finset.mem_filter.mp hi).2]
    apply norm_ne_zero_iff.mp
    rcases hW with rfl | rfl
    · rw [ht.1]; exact one_ne_zero
    rw [ht.2.1]; exact one_ne_zero
  rw [← double_product hs hp hW hz hg, ← double_product hs hp hW he' hg',
    ht.coupled_signs (hn z hz) (hn w he') hg he]

end ConductorDescent
