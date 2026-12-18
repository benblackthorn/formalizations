module

public import ConductorDescent.Applications.SharpClasses
import ConductorDescent.Applications.DiagonalPacking
import ConductorDescent.Applications.FiveAngles
import ConductorDescent.Applications.PowerLabels

/-!
# Two occurrences at each signed color

An occupied class of ten sites and a nonidentity fifth-power label
give exactly two occurrences of each color counted together with its
inverse. This counts both rows.
-/

public section

namespace ConductorDescent

variable {A B : CyclicTime 24 → ℂ}

theorem counted_class {ι : Type*} [Fintype ι] (W : ι → ℂ)
    {z : ℂ} (hz : z ≠ z⁻¹) :
    occurrences (orientedLabel ∘ W) (orientedLabel z) =
      occurrences W z + occurrences W z⁻¹ := by
  rw [occurrences_sum, occurrences_sum, occurrences_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Function.comp_apply]
  by_cases he : W i = z
  · rw [he, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hz, add_zero]
  by_cases hf : W i = z⁻¹
  · rw [ite_eq_right he, hf, oriented_inv, ite_eq_left rfl, ite_eq_left rfl, zero_add]
  have hg : orientedLabel (W i) ≠ orientedLabel z :=
    fun h => hf ((oriented_equal h).resolve_left he)
  rw [ite_eq_right hg, ite_eq_right he, ite_eq_right hf, zero_add]

theorem SharpPair.two_colors (hs : SharpPair A B)
    (hp : (A, B) ∈ normalizedPairs 125 (CyclicTime 24))
    {z : ℂ} (hm : z ^ 5 ∈ labels A ∪ labels B) (hz : z ^ 5 ≠ 1) :
    pairCount A B z + pairCount A B z⁻¹ = 2 := by
  have hi := inverse_ne_of_power (n := 2) (powers_of_labels (m := 25)
    hp.1.1 hp.1.2.1 _ hm) hz
  have he : z ≠ 1 := fun h => hz (by rw [h, one_pow])
  have ht := split_of_normalized (r := 5) (n := 2) (by simp [CyclicTime]) hp
  have hc := hs.2.1 _ (Finset.mem_image_of_mem _ hm)
  let W (i) := augmented A B i ^ 5
  change occurrences (orientedLabel ∘ W) (orientedLabel (z ^ 5)) = 10 at hc
  rw [counted_class W hi, ← inv_pow] at hc
  unfold W at hc
  rw [ht.augmented_multiplicity, ht.augmented_multiplicity, augmented_count A B he,
    augmented_count A B (mt inv_eq_one.mp he)] at hc
  omega

end ConductorDescent
