module

public import RFT31CompactRowLink
public import RFT31OriginalLiteralRosterData

public section

namespace RFT31.OriginalTernaryPremises.CompactLiteralRoster

/-- Physical data row 49, at its original length and ordering. -/
theorem checked049 :
    decodePacked ⟨25, 2186114338233, 2131272906777⟩ = Row049.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 26 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 50, at its original length and ordering. -/
theorem checked050 :
    decodePacked ⟨25, 1628229183993, 2379824461233⟩ = Row050.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 26 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 51, at its original length and ordering. -/
theorem checked051 :
    decodePacked ⟨25, 2381374142217, 1597450854483⟩ = Row051.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 26 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 52, at its original length and ordering. -/
theorem checked052 :
    decodePacked ⟨25, 2195412424137, 2464540355025⟩ = Row052.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 26 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 53, at its original length and ordering. -/
theorem checked053 :
    decodePacked ⟨25, 2195412424137, 1678034265651⟩ = Row053.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 26 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 54, at its original length and ordering. -/
theorem checked054 :
    decodePacked ⟨25, 1631328545961, 2409871110345⟩ = Row054.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 26 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 55, at its original length and ordering. -/
theorem checked055 :
    decodePacked ⟨25, 2468156277321, 2468156277321⟩ = Row055.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 26 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 56, at its original length and ordering. -/
theorem checked056 :
    decodePacked ⟨25, 2468156277321, 1251140144553⟩ = Row056.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 26 at j
  cases b <;> fin_cases j <;> rfl

end RFT31.OriginalTernaryPremises.CompactLiteralRoster
