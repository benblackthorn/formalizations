module

public import RFT31CompactRowLink
public import RFT31OriginalLiteralRosterData

public section

namespace RFT31.OriginalTernaryPremises.CompactLiteralRoster

/-- Physical data row 137, at its original length and ordering. -/
theorem checked137 :
    decodePacked ⟨43, 607503054758922516069, 625217549024496506283⟩ = Row137.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 138, at its original length and ordering. -/
theorem checked138 :
    decodePacked ⟨43, 928855668919442506245, 796520093294567747745⟩ = Row138.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 139, at its original length and ordering. -/
theorem checked139 :
    decodePacked ⟨43, 652132428332600647125, 588316942185799305051⟩ = Row139.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 140, at its original length and ordering. -/
theorem checked140 :
    decodePacked ⟨43, 597475744843552867431, 506237377903236580491⟩ = Row140.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 141, at its original length and ordering. -/
theorem checked141 :
    decodePacked ⟨43, 831893916847274607789, 801890671967915706297⟩ = Row141.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 142, at its original length and ordering. -/
theorem checked142 :
    decodePacked ⟨43, 517951530420575262795, 612467981018625225645⟩ = Row142.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 143, at its original length and ordering. -/
theorem checked143 :
    decodePacked ⟨43, 569155556882491672023, 815352754342230344169⟩ = Row143.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 144, at its original length and ordering. -/
theorem checked144 :
    decodePacked ⟨43, 972433625112053202573, 817134461638052148945⟩ = Row144.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

end RFT31.OriginalTernaryPremises.CompactLiteralRoster
