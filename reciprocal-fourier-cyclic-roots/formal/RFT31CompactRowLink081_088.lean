module

public import RFT31CompactRowLink
public import RFT31OriginalLiteralRosterData

public section

namespace RFT31.OriginalTernaryPremises.CompactLiteralRoster

/-- Physical data row 81, at its original length and ordering. -/
theorem checked081 :
    decodePacked ⟨34, 42563109962091798, 43277645619049158⟩ = Row081.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 35 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 82, at its original length and ordering. -/
theorem checked082 :
    decodePacked ⟨34, 48313883585945952, 35862823863901386⟩ = Row082.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 35 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 83, at its original length and ordering. -/
theorem checked083 :
    decodePacked ⟨34, 24270062585604480, 36320506137357678⟩ = Row083.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 35 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 84, at its original length and ordering. -/
theorem checked084 :
    decodePacked ⟨34, 24270062585604480, 31452334105411296⟩ = Row084.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 35 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 85, at its original length and ordering. -/
theorem checked085 :
    decodePacked ⟨34, 40871300830147080, 21046571412697908⟩ = Row085.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 35 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 86, at its original length and ordering. -/
theorem checked086 :
    decodePacked ⟨34, 31611264000225246, 41878345926035322⟩ = Row086.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 35 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 87, at its original length and ordering. -/
theorem checked087 :
    decodePacked ⟨34, 40435976920389372, 20334402808359678⟩ = Row087.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 35 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 88, at its original length and ordering. -/
theorem checked088 :
    decodePacked ⟨34, 31863834972044118, 32185779838261776⟩ = Row088.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 35 at j
  cases b <;> fin_cases j <;> rfl

end RFT31.OriginalTernaryPremises.CompactLiteralRoster
