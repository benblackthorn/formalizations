module

public import RFT31CompactRowLink
public import RFT31OriginalLiteralRosterData

public section

namespace RFT31.OriginalTernaryPremises.CompactLiteralRoster

/-- Physical data row 57, at its original length and ordering. -/
theorem checked057 :
    decodePacked ⟨25, 2468156277321, 2127829171257⟩ = Row057.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 26 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 58, at its original length and ordering. -/
theorem checked058 :
    decodePacked ⟨25, 2468156277321, 1646222758785⟩ = Row058.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 26 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 59, at its original length and ordering. -/
theorem checked059 :
    decodePacked ⟨25, 1526595939459, 1552510105947⟩ = Row059.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 26 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 60, at its original length and ordering. -/
theorem checked060 :
    decodePacked ⟨25, 1251140144553, 1251140144553⟩ = Row060.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 26 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 61, at its original length and ordering. -/
theorem checked061 :
    decodePacked ⟨25, 1251140144553, 1646222758785⟩ = Row061.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 26 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 62, at its original length and ordering. -/
theorem checked062 :
    decodePacked ⟨28, 27100268331084, 44110632179556⟩ = Row062.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 29 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 63, at its original length and ordering. -/
theorem checked063 :
    decodePacked ⟨28, 57306331312560, 44510813552556⟩ = Row063.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 29 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 64, at its original length and ordering. -/
theorem checked064 :
    decodePacked ⟨28, 39774900043404, 32722559273844⟩ = Row064.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 29 at j
  cases b <;> fin_cases j <;> rfl

end RFT31.OriginalTernaryPremises.CompactLiteralRoster
