module

public import RFT31CompactRowLink
public import RFT31OriginalLiteralRosterData

public section

namespace RFT31.OriginalTernaryPremises.CompactLiteralRoster

/-- Physical data row 97, at its original length and ordering. -/
theorem checked097 :
    decodePacked ⟨43, 862418432033823557439, 850096632931270367211⟩ = Row097.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 98, at its original length and ordering. -/
theorem checked098 :
    decodePacked ⟨43, 603078762743403810759, 809373977500452171507⟩ = Row098.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 99, at its original length and ordering. -/
theorem checked099 :
    decodePacked ⟨43, 838102872348559998495, 597298368927184593417⟩ = Row099.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 100, at its original length and ordering. -/
theorem checked100 :
    decodePacked ⟨43, 830313591413432777397, 648065178370539518931⟩ = Row100.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 101, at its original length and ordering. -/
theorem checked101 :
    decodePacked ⟨43, 497910594302880980535, 812192571177686700705⟩ = Row101.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 102, at its original length and ordering. -/
theorem checked102 :
    decodePacked ⟨43, 612674929002052666413, 807456256658768321955⟩ = Row102.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 103, at its original length and ordering. -/
theorem checked103 :
    decodePacked ⟨43, 495583818619028668461, 576789853196872909161⟩ = Row103.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 104, at its original length and ordering. -/
theorem checked104 :
    decodePacked ⟨43, 526171760135928085365, 926290609130096953515⟩ = Row104.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

end RFT31.OriginalTernaryPremises.CompactLiteralRoster
