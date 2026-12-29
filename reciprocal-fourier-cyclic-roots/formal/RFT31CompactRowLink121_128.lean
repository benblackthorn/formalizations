module

public import RFT31CompactRowLink
public import RFT31OriginalLiteralRosterData

public section

namespace RFT31.OriginalTernaryPremises.CompactLiteralRoster

/-- Physical data row 121, at its original length and ordering. -/
theorem checked121 :
    decodePacked ⟨43, 639744050422040133699, 915846713670693244383⟩ = Row121.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 122, at its original length and ordering. -/
theorem checked122 :
    decodePacked ⟨43, 838301958058546703403, 512694378837855281151⟩ = Row122.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 123, at its original length and ordering. -/
theorem checked123 :
    decodePacked ⟨43, 600854098046320580715, 804755103113557648917⟩ = Row123.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 124, at its original length and ordering. -/
theorem checked124 :
    decodePacked ⟨43, 510504036391856751381, 641264121490884316587⟩ = Row124.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 125, at its original length and ordering. -/
theorem checked125 :
    decodePacked ⟨43, 947744533159592744493, 641264183342952803955⟩ = Row125.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 126, at its original length and ordering. -/
theorem checked126 :
    decodePacked ⟨43, 869184918691183897605, 844222393146574652355⟩ = Row126.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 127, at its original length and ordering. -/
theorem checked127 :
    decodePacked ⟨43, 859879051302951704925, 461758930998792678225⟩ = Row127.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 128, at its original length and ordering. -/
theorem checked128 :
    decodePacked ⟨43, 919177550363462902947, 823665934159491239613⟩ = Row128.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

end RFT31.OriginalTernaryPremises.CompactLiteralRoster
