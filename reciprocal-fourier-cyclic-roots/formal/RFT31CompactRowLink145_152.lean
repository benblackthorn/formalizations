module

public import RFT31CompactRowLink
public import RFT31OriginalLiteralRosterData

public section

namespace RFT31.OriginalTernaryPremises.CompactLiteralRoster

/-- Physical data row 145, at its original length and ordering. -/
theorem checked145 :
    decodePacked ⟨43, 600576755065800441435, 804304753119169466013⟩ = Row145.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 146, at its original length and ordering. -/
theorem checked146 :
    decodePacked ⟨43, 931533504234699864123, 915265546551454278159⟩ = Row146.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 147, at its original length and ordering. -/
theorem checked147 :
    decodePacked ⟨43, 971886107212644231243, 624015227564697605031⟩ = Row147.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 148, at its original length and ordering. -/
theorem checked148 :
    decodePacked ⟨43, 527481834394906341243, 586844870298695423829⟩ = Row148.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 149, at its original length and ordering. -/
theorem checked149 :
    decodePacked ⟨43, 653782432239442308357, 786030054498641935305⟩ = Row149.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 150, at its original length and ordering. -/
theorem checked150 :
    decodePacked ⟨43, 528754836387933573525, 592418885791731999795⟩ = Row150.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 151, at its original length and ordering. -/
theorem checked151 :
    decodePacked ⟨43, 813801912292162553355, 605104824684782716605⟩ = Row151.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 152, at its original length and ordering. -/
theorem checked152 :
    decodePacked ⟨43, 832452580828417940271, 889404438391241962761⟩ = Row152.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

end RFT31.OriginalTernaryPremises.CompactLiteralRoster
