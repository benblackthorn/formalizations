module

public import RFT31CompactRowLink
public import RFT31OriginalLiteralRosterData

public section

namespace RFT31.OriginalTernaryPremises.CompactLiteralRoster

/-- Physical data row 73, at its original length and ordering. -/
theorem checked073 :
    decodePacked ⟨31, 1529909361841275, 873062047081107⟩ = Row073.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 32 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 74, at its original length and ordering. -/
theorem checked074 :
    decodePacked ⟨31, 1359363045276009, 938498514012549⟩ = Row074.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 32 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 75, at its original length and ordering. -/
theorem checked075 :
    decodePacked ⟨34, 41327430395280390, 17829106241737770⟩ = Row075.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 35 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 76, at its original length and ordering. -/
theorem checked076 :
    decodePacked ⟨34, 25185893674467888, 31625775838073736⟩ = Row076.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 35 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 77, at its original length and ordering. -/
theorem checked077 :
    decodePacked ⟨34, 42677883301079232, 23328780595493508⟩ = Row077.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 35 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 78, at its original length and ordering. -/
theorem checked078 :
    decodePacked ⟨34, 37727720413150194, 26728449331353894⟩ = Row078.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 35 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 79, at its original length and ordering. -/
theorem checked079 :
    decodePacked ⟨34, 47072327794901208, 19345478965562304⟩ = Row079.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 35 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 80, at its original length and ordering. -/
theorem checked080 :
    decodePacked ⟨34, 43432827000205680, 30968318055865554⟩ = Row080.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 35 at j
  cases b <;> fin_cases j <;> rfl

end RFT31.OriginalTernaryPremises.CompactLiteralRoster
