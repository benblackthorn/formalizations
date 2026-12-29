module

public import RFT31CompactRowLink
public import RFT31OriginalLiteralRosterData

public section

namespace RFT31.OriginalTernaryPremises.CompactLiteralRoster

/-- Physical data row 41, at its original length and ordering. -/
theorem checked041 :
    decodePacked ⟨25, 1589065706259, 1466170424073⟩ = Row041.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 26 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 42, at its original length and ordering. -/
theorem checked042 :
    decodePacked ⟨25, 1596421548081, 1571018051547⟩ = Row042.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 26 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 43, at its original length and ordering. -/
theorem checked043 :
    decodePacked ⟨25, 2135886808545, 1595637141003⟩ = Row043.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 26 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 44, at its original length and ordering. -/
theorem checked044 :
    decodePacked ⟨25, 1213254882891, 1571237882523⟩ = Row044.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 26 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 45, at its original length and ordering. -/
theorem checked045 :
    decodePacked ⟨25, 2053554273603, 1466306749233⟩ = Row045.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 26 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 46, at its original length and ordering. -/
theorem checked046 :
    decodePacked ⟨25, 1382427845667, 1024696450611⟩ = Row046.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 26 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 47, at its original length and ordering. -/
theorem checked047 :
    decodePacked ⟨25, 2508495698889, 1303135464771⟩ = Row047.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 26 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 48, at its original length and ordering. -/
theorem checked048 :
    decodePacked ⟨25, 2252213021457, 1367283774249⟩ = Row048.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 26 at j
  cases b <;> fin_cases j <;> rfl

end RFT31.OriginalTernaryPremises.CompactLiteralRoster
