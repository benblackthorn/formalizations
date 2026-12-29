module

public import RFT31CompactRowLink
public import RFT31OriginalLiteralRosterData

public section

namespace RFT31.OriginalTernaryPremises.CompactLiteralRoster

/-- Physical data row 25, at its original length and ordering. -/
theorem checked025 :
    decodePacked ⟨19, 2276343027, 2047027149⟩ = Row025.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 20 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 26, at its original length and ordering. -/
theorem checked026 :
    decodePacked ⟨19, 3311125785, 2304805761⟩ = Row026.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 20 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 27, at its original length and ordering. -/
theorem checked027 :
    decodePacked ⟨22, 82494380988, 50676735546⟩ = Row027.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 23 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 28, at its original length and ordering. -/
theorem checked028 :
    decodePacked ⟨22, 61419117348, 60551611650⟩ = Row028.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 23 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 29, at its original length and ordering. -/
theorem checked029 :
    decodePacked ⟨22, 61289839404, 78764806062⟩ = Row029.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 23 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 30, at its original length and ordering. -/
theorem checked030 :
    decodePacked ⟨25, 1676862140859, 1188155351817⟩ = Row030.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 26 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 31, at its original length and ordering. -/
theorem checked031 :
    decodePacked ⟨25, 1487478537603, 1313609911353⟩ = Row031.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 26 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 32, at its original length and ordering. -/
theorem checked032 :
    decodePacked ⟨25, 1578245277843, 1636540082073⟩ = Row032.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 26 at j
  cases b <;> fin_cases j <;> rfl

end RFT31.OriginalTernaryPremises.CompactLiteralRoster
