module

public import Cyc22DigitsLabelCentralFlatJetDuoTagCount

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

/-- Ordered b=3, e=5, two doubles and two holes. The
second cardinality is joint on the actual paired masks. -/
theorem four_exact (q : C22ProjectiveRoot) :
    (sectorMasks q 4).card = 338800 ∧
      (jointIn q (sectorMasks q 4)).card = 338800 := by
  rw [DuoPlate.four_live]
  exact ⟨DuoPlate.ordered_four q,DuoPlate.ordered_four q⟩

theorem sector_four (q : C22ProjectiveRoot) : SectorCheck q 4 :=
  (four_count q).mpr (four_exact q).1

theorem after_four {q : C22ProjectiveRoot}
    (rest : ∀ i : Fin 8, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 4 → SectorCheck q i) :
    FrontHistogram q ∧ FrontJoint q := by
  apply after_three
  intro i h₀ h₁ h₂ h₃
  by_cases hi : i = 4
  · rw [hi]
    exact sector_four q
  exact rest i h₀ h₁ h₂ h₃ hi

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
