module

public import RFT31CompactRowLink
public import RFT31OriginalLiteralRosterData

public section

namespace RFT31.OriginalTernaryPremises.CompactLiteralRoster

/-- Physical data row 33, at its original length and ordering. -/
theorem checked033 :
    decodePacked ⟨25, 2171576212713, 1367935828083⟩ = Row033.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 26 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 34, at its original length and ordering. -/
theorem checked034 :
    decodePacked ⟨25, 1532876032827, 1392297745617⟩ = Row034.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 26 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 35, at its original length and ordering. -/
theorem checked035 :
    decodePacked ⟨25, 2158562872593, 1571018051547⟩ = Row035.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 26 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 36, at its original length and ordering. -/
theorem checked036 :
    decodePacked ⟨25, 2158562872593, 1649586815163⟩ = Row036.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 26 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 37, at its original length and ordering. -/
theorem checked037 :
    decodePacked ⟨25, 1649587996305, 1438734131451⟩ = Row037.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 26 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 38, at its original length and ordering. -/
theorem checked038 :
    decodePacked ⟨25, 1649587996305, 1595637141003⟩ = Row038.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 26 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 39, at its original length and ordering. -/
theorem checked039 :
    decodePacked ⟨25, 1586730217707, 1634555024865⟩ = Row039.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 26 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 40, at its original length and ordering. -/
theorem checked040 :
    decodePacked ⟨25, 1682161309899, 1459967386401⟩ = Row040.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 26 at j
  cases b <;> fin_cases j <;> rfl

end RFT31.OriginalTernaryPremises.CompactLiteralRoster
