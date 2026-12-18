module

public import ConductorDescent.SmallNorm.SeptCFirst0
public import ConductorDescent.SmallNorm.SeptCFirst1
public import ConductorDescent.SmallNorm.SeptCFirst2
public import ConductorDescent.SmallNorm.SeptCSecond0
public import ConductorDescent.SmallNorm.SeptCSecond1
public import ConductorDescent.SmallNorm.SeptCSecond2
public import ConductorDescent.SmallNorm.SeptCThird0
public import ConductorDescent.SmallNorm.SeptCThird1
public import ConductorDescent.SmallNorm.SeptCThird2
public import ConductorDescent.SmallNorm.SeptCPrediction0
public import ConductorDescent.SmallNorm.SeptCPrediction1
public import ConductorDescent.SmallNorm.SeptCPrediction2
public import ConductorDescent.SmallNorm.SeptCChoice0
public import ConductorDescent.SmallNorm.SeptCChoice1
public import ConductorDescent.SmallNorm.SeptCChoice2
public import ConductorDescent.SmallNorm.SeptCDouble0
public import ConductorDescent.SmallNorm.SeptCDouble1
public import ConductorDescent.SmallNorm.SeptCDouble2

/-!
# Cyclic time, all comparisons for seventh roots
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

/-- Cyclic tables for contrast tests, principal predictions and repeated edges. -/
@[expose]
def verdictC : Verdict :=
  ⟨⟨51941394091073214960634920443398441908975835301327399564757544504729441052314,
    72522, indexCFirst0, indexCFirst1, indexCFirst2⟩,
  ⟨24815451060545720480610791700404547533805796374080324774837855606406665554820,
    6343, indexCSecond0, indexCSecond1, indexCSecond2⟩,
  ⟨28752039714768303273533706559763795184207820692605849842591597816350003356841,
    123, indexCThird0, indexCThird1, indexCThird2⟩,
  ⟨39704544702166655166149808773790188796183458966712768760651712477401974217145,
    99, indexCPrediction0, indexCPrediction1, indexCPrediction2⟩,
  ⟨48837565633625228808578575612977395184616924574276759646376088651857064429381,
    20526, indexCChoice0, indexCChoice1, indexCChoice2⟩,
  ⟨50064759208897639119207879095099898076072007987749093272386076850559739902227,
    344, indexCDouble0, indexCDouble1, indexCDouble2⟩⟩

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
