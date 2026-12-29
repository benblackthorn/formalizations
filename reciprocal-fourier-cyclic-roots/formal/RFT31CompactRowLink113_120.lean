module

public import RFT31CompactRowLink
public import RFT31OriginalLiteralRosterData

public section

namespace RFT31.OriginalTernaryPremises.CompactLiteralRoster

/-- Physical data row 113, at its original length and ordering. -/
theorem checked113 :
    decodePacked ⟨43, 610049039256726739821, 909838863813607024329⟩ = Row113.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 114, at its original length and ordering. -/
theorem checked114 :
    decodePacked ⟨43, 939639563503334821575, 567172994455817183169⟩ = Row114.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 115, at its original length and ordering. -/
theorem checked115 :
    decodePacked ⟨43, 599058158843597237559, 898081636271922221193⟩ = Row115.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 116, at its original length and ordering. -/
theorem checked116 :
    decodePacked ⟨43, 807173121048467903235, 574970471212902674175⟩ = Row116.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 117, at its original length and ordering. -/
theorem checked117 :
    decodePacked ⟨43, 829239022718271157221, 800364469636123127865⟩ = Row117.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 118, at its original length and ordering. -/
theorem checked118 :
    decodePacked ⟨43, 519838800556710098907, 802077060210778083429⟩ = Row118.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 119, at its original length and ordering. -/
theorem checked119 :
    decodePacked ⟨43, 642314696102487469503, 811619649023823004779⟩ = Row119.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 120, at its original length and ordering. -/
theorem checked120 :
    decodePacked ⟨43, 533484761503362725817, 468384079748625421605⟩ = Row120.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

end RFT31.OriginalTernaryPremises.CompactLiteralRoster
