module

public import ConductorDescent.SmallNorm.SeptDFirst0
public import ConductorDescent.SmallNorm.SeptDFirst1
public import ConductorDescent.SmallNorm.SeptDFirst2
public import ConductorDescent.SmallNorm.SeptDSecond0
public import ConductorDescent.SmallNorm.SeptDSecond1
public import ConductorDescent.SmallNorm.SeptDSecond2
public import ConductorDescent.SmallNorm.SeptDThird0
public import ConductorDescent.SmallNorm.SeptDThird1
public import ConductorDescent.SmallNorm.SeptDThird2
public import ConductorDescent.SmallNorm.SeptDPrediction0
public import ConductorDescent.SmallNorm.SeptDPrediction1
public import ConductorDescent.SmallNorm.SeptDPrediction2
public import ConductorDescent.SmallNorm.SeptDChoice0
public import ConductorDescent.SmallNorm.SeptDChoice1
public import ConductorDescent.SmallNorm.SeptDChoice2

/-!
# Dihedral time, all comparisons for seventh roots
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

/-- Dihedral comparison tables with a constant zero lookup for repeated edges. -/
@[expose]
def verdictD : Verdict :=
  ⟨⟨50422215142099329649213612328808674880032129911391127913425781706710730933712,
    36655, indexDFirst0, indexDFirst1, indexDFirst2⟩,
  ⟨2502058927912422301872517197120210732209271557365576339243698235339016566146,
    2548, indexDSecond0, indexDSecond1, indexDSecond2⟩,
  ⟨4451044243493981270200185450435780414816732738103979037688913357615096183438,
    91, indexDThird0, indexDThird1, indexDThird2⟩,
  ⟨43888307152698114943734231155674136346137544606130781312898355930795967603223,
    123, indexDPrediction0, indexDPrediction1, indexDPrediction2⟩,
  ⟨26225827878452831959500513113173852083287099937466866930611394646037801735128,
    20526, indexDChoice0, indexDChoice1, indexDChoice2⟩,
  ⟨49118948062063354761290080196018866360819105139615519970055232898668860409610,
    7, fun _ => 0, fun _ => 0, fun _ => 0⟩⟩

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
