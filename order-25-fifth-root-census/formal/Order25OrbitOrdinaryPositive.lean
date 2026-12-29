module

public import Order25OrbitAffinePositive
import Order25OrbitOrdinaryBoth

public section

/- Count the 5,536 ordinary exponent-table classes with both translations at ζ = exp(2πi/5). -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
namespace Positive

/-- A member of the ordinary class is Butson and admits nontrivial translations on both sides. -/
@[expose]
def OnBoth (q : OriginalClasses) : Prop :=
  ∃ A : Table, tag A=q ∧ Butson A ∧ HasTranslation A ∧ HasColumn A

/-- Ordinary complex Butson classes with translations on both sides. -/
abbrev BothPositions := {q : OriginalClasses // OnBoth q}

theorem on_both_iff (q : OriginalClasses) : OnBoth q ↔ Intersection fifth q := by
  simp only [OnBoth,Intersection,butson_iff]

/-- Identify the two-sided complex classes with the classes for the positive fifth character. -/
@[expose]
noncomputable def bothIdentify : BothPositions ≃ BothClasses fifth where
  toFun q := ⟨q.val,(on_both_iff _).mp q.property⟩
  invFun q := ⟨q.val,(on_both_iff _).mpr q.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Enumerate complex classes with both translations via the corresponding character model. -/
@[instance_reducible] noncomputable def bothPositionsTable : Fintype BothPositions := by
  letI : Fintype (BothClasses fifth) := Plain.bothTable fifth
  exact Fintype.ofEquiv (BothClasses fifth) bothIdentify.symm

theorem original_both : @Fintype.card BothPositions bothPositionsTable = 5536 := by
  let : Fintype (BothClasses fifth) := Plain.bothTable fifth
  let : Fintype BothPositions := bothPositionsTable
  exact (Fintype.card_congr bothIdentify).trans (Plain.both_count fifth)

end Positive
end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
