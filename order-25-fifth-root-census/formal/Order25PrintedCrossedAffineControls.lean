module

public import Order25PrintedCrossedAffineDimensions

/-! Check the fixed dimension for k ↦ k + 1 and count the four nonzero translations. -/

public section
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine

open TransposeJoin

/-- The affine map k ↦ k + 1 represents the nonzero translations. -/
abbrev translationLabel : Aff := (u1, 1)

private theorem translation_label_type : crossedType translationLabel = 1 := by decide

/-- Exercise both the actual nonzero translation and its printed type count. -/
theorem printedCrossedAffine_translation :
    Module.finrank Five
      (LinearMap.ker (jLinear translationLabel.1.val translationLabel.2 - LinearMap.id)) = 2 ∧
    (∃ K : Submodule Five Grid,
      (∀ x : Grid, x ∈ K ↔ x = J translationLabel.1.val translationLabel.2 x) ∧
        Module.finrank Five K = 2) ∧
    (Finset.univ.filter (fun c : Aff => crossedType c = 1)).card = 4 := by
  have native := crossed_affine_native.1 translationLabel
  have printed := printedCrossedAffine.1 translationLabel
  have printedCount := printedCrossedAffine.2 (1 : Fin 5)
  exact ⟨by simpa [translation_label_type, printedCrossedDimension] using native,
    by simpa [translation_label_type] using printed, printedCount⟩

/-- Counting those 20 original labels directly rules out five nonzero translations. -/
theorem fifth_translation_refuted :
    ¬ ((Finset.univ.filter (fun c : Aff => crossedType c = 1)).card = 5) := by
  have actual : (Finset.univ.filter (fun c : Aff => crossedType c = 1)).card = 4 := by
    decide
  intro wrong
  exact (by decide : (4 : ℕ) ≠ 5) (actual.symm.trans wrong)

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
end
