module

public import RFT31CompactRowLink
public import RFT31OriginalLiteralRosterData

public section

namespace RFT31.OriginalTernaryPremises.CompactLiteralRoster

/-- Physical data row 1, at its original length and ordering. -/
theorem checked001 :
    decodePacked ⟨1, 7, 7⟩ = Row001.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 2 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 2, at its original length and ordering. -/
theorem checked002 :
    decodePacked ⟨4, 156, 156⟩ = Row002.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 5 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 3, at its original length and ordering. -/
theorem checked003 :
    decodePacked ⟨7, 6357, 5637⟩ = Row003.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 8 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 4, at its original length and ordering. -/
theorem checked004 :
    decodePacked ⟨7, 4197, 4197⟩ = Row004.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 8 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 5, at its original length and ordering. -/
theorem checked005 :
    decodePacked ⟨10, 150606, 111096⟩ = Row005.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 11 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 6, at its original length and ordering. -/
theorem checked006 :
    decodePacked ⟨10, 154476, 111150⟩ = Row006.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 11 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 7, at its original length and ordering. -/
theorem checked007 :
    decodePacked ⟨13, 4537791, 4561059⟩ = Row007.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 14 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 8, at its original length and ordering. -/
theorem checked008 :
    decodePacked ⟨13, 2626515, 2792457⟩ = Row008.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 14 at j
  cases b <;> fin_cases j <;> rfl

end RFT31.OriginalTernaryPremises.CompactLiteralRoster
