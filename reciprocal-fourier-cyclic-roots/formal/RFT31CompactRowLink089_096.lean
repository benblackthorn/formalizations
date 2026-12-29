module

public import RFT31CompactRowLink
public import RFT31OriginalLiteralRosterData

public section

namespace RFT31.OriginalTernaryPremises.CompactLiteralRoster

/-- Physical data row 89, at its original length and ordering. -/
theorem checked089 :
    decodePacked ⟨37, 1196041251598043787, 1176391956223675089⟩ = Row089.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 38 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 90, at its original length and ordering. -/
theorem checked090 :
    decodePacked ⟨37, 1159570255325289507, 811367002225877067⟩ = Row090.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 38 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 91, at its original length and ordering. -/
theorem checked091 :
    decodePacked ⟨37, 836603905947960879, 794734887973574421⟩ = Row091.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 38 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 92, at its original length and ordering. -/
theorem checked092 :
    decodePacked ⟨37, 1159623350955404829, 631621427014629783⟩ = Row092.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 38 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 93, at its original length and ordering. -/
theorem checked093 :
    decodePacked ⟨37, 1294441487020393281, 1115255602970141589⟩ = Row093.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 38 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 94, at its original length and ordering. -/
theorem checked094 :
    decodePacked ⟨40, 23613778089690624828, 14545818589827653388⟩ = Row094.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 41 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 95, at its original length and ordering. -/
theorem checked095 :
    decodePacked ⟨40, 16475039651843226666, 21539348062653313170⟩ = Row095.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 41 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 96, at its original length and ordering. -/
theorem checked096 :
    decodePacked ⟨40, 23381519976357156666, 17488547216003860524⟩ = Row096.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 41 at j
  cases b <;> fin_cases j <;> rfl

end RFT31.OriginalTernaryPremises.CompactLiteralRoster
