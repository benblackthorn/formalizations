module

public import ConductorDescent.Applications.TwinSigns

/-!
# Necessary parity test for a sharp pair

This test only uses labels, their numbers of physical sites and
the sums of the time signs at each label. It includes one exact
energy identity, the off-diagonal congruences and the common
absolute imbalance of two single slots in one signed class.
-/

public section

namespace ConductorDescent

private theorem parity_total (W : CyclicTime 24 → ℂ) :
    ∑ z ∈ Finset.univ.image W, imbalance W z = 0 := by
  unfold imbalance
  rw [Finset.sum_comm]
  refine Eq.trans ?_ parity_sum
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem _ hi)]

theorem SharpPair.parity_test {A B : CyclicTime 24 → ℂ} (hs : SharpPair A B)
    (hp : (A, B) ∈ normalizedPairs 125 (CyclicTime 24)) :
    (∑ u ∈ Finset.univ.image (fifthWord A), imbalance (fifthWord A) u = 0) ∧
    (∑ u ∈ Finset.univ.image (fifthWord B), imbalance (fifthWord B) u = 0) ∧
    rowWeight A + rowWeight B = 200 ∧
    (∀ z, z ≠ 1 → (5 : ℤ) ∣ parityBin (fifthWord A) z + parityBin (fifthWord B) z) ∧
    (∀ u ∈ labels A ∪ labels B, u ≠ 1 → ∀ q r : Slot, q.Single A B u → r.Single A B u →
      q.bias A B u = r.bias A B u ∨ q.bias A B u = -r.bias A B u) := by
  have ht := split_of_normalized (r := 5) (n := 2) (by simp [CyclicTime]) hp
  refine ⟨parity_total _, parity_total _, ?_, fun _ => ht.parity_divisible,
    fun _ hm hu _ _ => Slot.twin_signs hs hp hu hm⟩
  rw [(hs.shape hp (Or.inl rfl)).weight, (hs.shape hp (Or.inr rfl)).weight]
  have := ht.parity_energy
  omega

end ConductorDescent
