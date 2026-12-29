module

public import RFT31CompactRowLink
public import RFT31OriginalLiteralRosterData

public section

namespace RFT31.OriginalTernaryPremises.CompactLiteralRoster

/-- Physical data row 129, at its original length and ordering. -/
theorem checked129 :
    decodePacked ⟨43, 647339488668306459711, 917089059914676611955⟩ = Row129.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 130, at its original length and ordering. -/
theorem checked130 :
    decodePacked ⟨43, 485498558398586656059, 938298978946647273789⟩ = Row130.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 131, at its original length and ordering. -/
theorem checked131 :
    decodePacked ⟨43, 946184701942883312109, 916701767962902732123⟩ = Row131.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 132, at its original length and ordering. -/
theorem checked132 :
    decodePacked ⟨43, 540879155108802296325, 921120672070154639475⟩ = Row132.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 133, at its original length and ordering. -/
theorem checked133 :
    decodePacked ⟨43, 528002517816766393461, 923892114136406006763⟩ = Row133.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 134, at its original length and ordering. -/
theorem checked134 :
    decodePacked ⟨43, 626436803264581358523, 604878078955707312309⟩ = Row134.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 135, at its original length and ordering. -/
theorem checked135 :
    decodePacked ⟨43, 934461054990655493301, 957694257702584422515⟩ = Row135.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 136, at its original length and ordering. -/
theorem checked136 :
    decodePacked ⟨43, 848934908175762448515, 646964605540682095797⟩ = Row136.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

end RFT31.OriginalTernaryPremises.CompactLiteralRoster
