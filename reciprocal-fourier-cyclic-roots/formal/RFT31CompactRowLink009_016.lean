module

public import RFT31CompactRowLink
public import RFT31OriginalLiteralRosterData

public section

namespace RFT31.OriginalTernaryPremises.CompactLiteralRoster

/-- Physical data row 9, at its original length and ordering. -/
theorem checked009 :
    decodePacked ⟨16, 109758078, 65677536⟩ = Row009.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 17 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 10, at its original length and ordering. -/
theorem checked010 :
    decodePacked ⟨16, 109633122, 108363072⟩ = Row010.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 17 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 11, at its original length and ordering. -/
theorem checked011 :
    decodePacked ⟨16, 61994268, 80846730⟩ = Row011.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 17 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 12, at its original length and ordering. -/
theorem checked012 :
    decodePacked ⟨16, 74398284, 79317774⟩ = Row012.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 17 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 13, at its original length and ordering. -/
theorem checked013 :
    decodePacked ⟨19, 2142690003, 1845913761⟩ = Row013.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 20 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 14, at its original length and ordering. -/
theorem checked014 :
    decodePacked ⟨19, 2184122961, 1877658507⟩ = Row014.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 20 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 15, at its original length and ordering. -/
theorem checked015 :
    decodePacked ⟨19, 2257494327, 1926246807⟩ = Row015.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 20 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 16, at its original length and ordering. -/
theorem checked016 :
    decodePacked ⟨19, 3309143895, 1706590125⟩ = Row016.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 20 at j
  cases b <;> fin_cases j <;> rfl

end RFT31.OriginalTernaryPremises.CompactLiteralRoster
