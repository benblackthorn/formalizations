module

public import Cyc22DigitsLabelCentralFlatJetDuoCard

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

/-- The original directed b=3,e=4,two-double domain.
The joint count uses the same mask and its true complement. -/
theorem three_exact (q : C22ProjectiveRoot) :
    (sectorMasks q 3).card = 290400 ∧
      (jointIn q (sectorMasks q 3)).card = 290400 := by
  rw [DuoPlate.three_live]
  exact ⟨DuoPlate.ordered_three q,DuoPlate.ordered_three q⟩

theorem sector_three (q : C22ProjectiveRoot) : SectorCheck q 3 :=
  (three_checkpoint q).mpr (three_exact q).1

theorem after_three {q : C22ProjectiveRoot}
    (rest : ∀ i : Fin 8, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → SectorCheck q i) :
    FrontHistogram q ∧ FrontJoint q := by
  apply after_two
  intro i h₀ h₁ h₂
  by_cases hi : i = 3
  · rw [hi]
    exact sector_three q
  exact rest i h₀ h₁ h₂ hi

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
