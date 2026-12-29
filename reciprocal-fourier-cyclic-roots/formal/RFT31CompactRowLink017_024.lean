module

public import RFT31CompactRowLink
public import RFT31OriginalLiteralRosterData

public section

namespace RFT31.OriginalTernaryPremises.CompactLiteralRoster

/-- Physical data row 17, at its original length and ordering. -/
theorem checked017 :
    decodePacked ⟨19, 3051229527, 2994963687⟩ = Row017.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 20 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 18, at its original length and ordering. -/
theorem checked018 :
    decodePacked ⟨19, 2273969727, 3267926325⟩ = Row018.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 20 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 19, at its original length and ordering. -/
theorem checked019 :
    decodePacked ⟨19, 3376007127, 1402451235⟩ = Row019.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 20 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 20, at its original length and ordering. -/
theorem checked020 :
    decodePacked ⟨19, 3351210435, 2872746435⟩ = Row020.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 20 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 21, at its original length and ordering. -/
theorem checked021 :
    decodePacked ⟨19, 2280201543, 1497521691⟩ = Row021.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 20 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 22, at its original length and ordering. -/
theorem checked022 :
    decodePacked ⟨19, 1935811737, 2492897097⟩ = Row022.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 20 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 23, at its original length and ordering. -/
theorem checked023 :
    decodePacked ⟨19, 2824898193, 3382604823⟩ = Row023.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 20 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 24, at its original length and ordering. -/
theorem checked024 :
    decodePacked ⟨19, 2278673073, 2477550411⟩ = Row024.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 20 at j
  cases b <;> fin_cases j <;> rfl

end RFT31.OriginalTernaryPremises.CompactLiteralRoster
