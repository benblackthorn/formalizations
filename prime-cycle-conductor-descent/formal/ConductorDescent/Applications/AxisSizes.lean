module

public import ConductorDescent.Applications.ProgressionDigits
import ConductorDescent.Applications.CycleOccurrences

/-!
# Choosing two opposite single slots

All five labels are occupied. Every nonzero digit contributes a
positive multiple of five sites. Since the mark at zero leaves
at least four sites, at least one of the opposite pairs has
exactly five sites at both labels.
-/

public section

namespace ConductorDescent.Progression

variable {A : CyclicTime 29 → ℂ} {ζ : ℂ} {s i : Fin 25}

private theorem size_total (ha : OnAxis A ζ s) (hζ : IsPrimitiveRoot ζ 25) :
    ∑ i ∈ axis s, (maskAt A ζ i).card = 29 := by
  have hm : ∑ z ∈ rowLabels 5 A, (physicalBlock A 5 z).card = 29 := by
    have hh (i : ZMod 29) (_ : i ∈ Finset.univ) :
        A (Multiplicative.ofAdd i) ^ 5 ∈ rowLabels 5 A :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    simp only [physicalBlock, labelBlock, Function.comp_apply,
      Finset.sum_card_fiberwise_eq_card_filter, Finset.filter_true_of_mem hh,
      Finset.card_univ, ZMod.card]
  rw [ha, Finset.sum_image (SharpData.phase_injective hζ).injOn] at hm
  exact hm

theorem axis_size (h : SplitsIntoCycles 6 5 (completedRow A)) (hζ : IsPrimitiveRoot ζ 25)
    (ha : OnAxis A ζ s) (hi : i ∈ axis s) :
    let n := (maskAt A ζ i).card
    0 < n ∧ 5 ∣ n + (if i = 0 then 1 else 0) := by
  have hm : SharpData.phase ζ i ∈ rowLabels 5 A := by
    rw [ha]
    exact Finset.mem_image_of_mem _ hi
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hm
  refine ⟨Finset.card_pos.mpr ⟨x.toAdd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩, ?_⟩
  have he := slot_count h (dvd_refl _) (SharpData.phase ζ i)
  have hi' : 1 = SharpData.phase ζ i ↔ i = 0 := by
    rw [← SharpData.phase_zero ζ, (SharpData.phase_injective hζ).eq_iff, eq_comm]
  rw [occurrences_sum, Fintype.sum_option, ← Multiplicative.ofAdd.sum_comp] at he
  simp only [completedRow, Option.elim_none, Option.elim_some, one_pow, hi'] at he
  dsimp only [maskAt, physicalBlock, labelBlock]
  rw [Finset.card_filter, Nat.add_comm]
  exact he

theorem single_side (h : SplitsIntoCycles 6 5 (completedRow A)) (hζ : IsPrimitiveRoot ζ 25)
    (ha : OnAxis A ζ s) (hs : s = 1 ∨ s = 7) :
    ((maskAt A ζ (-s)).card = 5 ∧ (maskAt A ζ s).card = 5) ∨
    ((maskAt A ζ (-(2 * s))).card = 5 ∧ (maskAt A ζ (2 * s)).card = 5) := by
  have he := size_total ha hζ
  have h₀ := axis_size h hζ ha (show 0 ∈ axis s by simp [axis])
  have h₁ := axis_size h hζ ha (show s ∈ axis s by simp [axis])
  have h₂ := axis_size h hζ ha (show 2 * s ∈ axis s by simp [axis])
  have h₃ := axis_size h hζ ha (show -s ∈ axis s by simp [axis])
  have h₄ := axis_size h hζ ha (show -(2 * s) ∈ axis s by simp [axis])
  obtain ⟨_, _, _, _, hn, hn', _⟩ := separated hs
  simp only [hn, hn', neg_eq_zero, ite_true, ite_false] at h₀ h₁ h₂ h₃ h₄
  rcases hs with rfl | rfl <;>
    simp (disch := decide) only [axis, Finset.sum_insert, Finset.sum_singleton] at he <;> omega

end ConductorDescent.Progression
