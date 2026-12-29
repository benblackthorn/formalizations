module

public import Cyc22DigitsLabelCentralFlatJetTrim
public import Cyc22DigitsLabelCentralFlatJetExhaust

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

/-- Jets are rededuced from the original signed word after
a single simultaneous row normalization. -/
theorem puncture_exclusion (q : C22ProjectiveRoot) : PunctureExclusion := by
  intro u v N y t m hl hy ht hz _
  exact forced_pin q m hl hy ht hz

theorem sector_two (q : C22ProjectiveRoot) : SectorCheck q 2 :=
  sector_two_of_exclusion (puncture_exclusion q) q

theorem after_two {q : C22ProjectiveRoot}
    (rest : ∀ i : Fin 8, i ≠ 0 → i ≠ 1 → i ≠ 2 → SectorCheck q i) :
    FrontHistogram q ∧ FrontJoint q := by
  apply after_one
  intro i h₀ h₁
  by_cases hi : i = 2
  · rw [hi]
    exact sector_two q
  exact rest i h₀ h₁ hi

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
