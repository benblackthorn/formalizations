module

public import RFT31CompactRowLink
public import RFT31OriginalLiteralRosterData

public section

namespace RFT31.OriginalTernaryPremises.CompactLiteralRoster

/-- Physical data row 65, at its original length and ordering. -/
theorem checked065 :
    decodePacked ⟨28, 27613690177194, 44872618067046⟩ = Row065.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 29 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 66, at its original length and ordering. -/
theorem checked066 :
    decodePacked ⟨28, 42849327324402, 60846918192828⟩ = Row066.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 29 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 67, at its original length and ordering. -/
theorem checked067 :
    decodePacked ⟨31, 1063313221308255, 737087393892033⟩ = Row067.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 32 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 68, at its original length and ordering. -/
theorem checked068 :
    decodePacked ⟨31, 1180582895413845, 754336001514825⟩ = Row068.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 32 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 69, at its original length and ordering. -/
theorem checked069 :
    decodePacked ⟨31, 1711138092711615, 1160508114813969⟩ = Row069.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 32 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 70, at its original length and ordering. -/
theorem checked070 :
    decodePacked ⟨31, 820297084354605, 917138940165459⟩ = Row070.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 32 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 71, at its original length and ordering. -/
theorem checked071 :
    decodePacked ⟨31, 977622607875483, 775718343840429⟩ = Row071.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 32 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 72, at its original length and ordering. -/
theorem checked072 :
    decodePacked ⟨31, 981294983485659, 1202133266921691⟩ = Row072.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 32 at j
  cases b <;> fin_cases j <;> rfl

end RFT31.OriginalTernaryPremises.CompactLiteralRoster
