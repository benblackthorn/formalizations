module

public import RFT31CompactRowLink
public import RFT31OriginalLiteralRosterData

public section

namespace RFT31.OriginalTernaryPremises.CompactLiteralRoster

/-- Physical data row 153, at its original length and ordering. -/
theorem checked153 :
    decodePacked ⟨43, 979700359437252099495, 781341646524683138865⟩ = Row153.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 154, at its original length and ordering. -/
theorem checked154 :
    decodePacked ⟨43, 821515849783030793799, 889388188243001973297⟩ = Row154.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 155, at its original length and ordering. -/
theorem checked155 :
    decodePacked ⟨43, 617516788568454959823, 451734033314108557161⟩ = Row155.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

end RFT31.OriginalTernaryPremises.CompactLiteralRoster
