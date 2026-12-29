module

public import Cyc22ActualMatchedM10MomentOnlyInputs
public import Cyc22ActualMatchedM10ZeroOverlapFields
public import Cyc22R3W1ActualMomentFields

public section

/-! Actual C22 mixed cap-ten obstruction from the two exact moment fields on the same chosen
normalization. Both use the original matched generator, inverse generator, support statistics,
and literal overlap expressions. Caps and reverse liveness remain part of that receiver; each
moment field already takes the stronger exact three-site scope directly. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] c22MatchedCyclotomic11Field

theorem c22ActualMatchedM10MomentOnlyInputs_of_overlap_fields (q : C22ProjectiveRoot) :
    C22ActualMatchedM10MomentOnlyCaseInputs q := by
  unfold C22ActualMatchedM10MomentOnlyCaseInputs
  intro a b
  dsimp only
  intro hLive _hTime _hFrequency
  have hZero := c22ActualMatchedM10_wzero_fields q a b hLive
  have hOne := c22ActualMatchedM10_wone_fields q a b hLive
  refine ⟨⟨hZero.1, hOne.1⟩, ?_⟩
  intro hInv _hReverseLive
  exact ⟨hZero.2 hInv, hOne.2 hInv⟩

theorem c22ActualMixedCapTenParityObstruction_holds (q : C22ProjectiveRoot) :
    C22ActualMixedCapTenParityObstruction q :=
  c22ActualMixedCapTenParityObstruction_of_momentOnly_matched_case_inputs q
    (c22ActualMatchedM10MomentOnlyInputs_of_overlap_fields q)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
