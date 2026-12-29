module

public import RFT31CompactRowLink
public import RFT31OriginalLiteralRosterData

public section

namespace RFT31.OriginalTernaryPremises.CompactLiteralRoster

/-- Physical data row 105, at its original length and ordering. -/
theorem checked105 :
    decodePacked ⟨43, 531773851949170797789, 916421904016325865963⟩ = Row105.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 106, at its original length and ordering. -/
theorem checked106 :
    decodePacked ⟨43, 653648842786261520421, 807452581120780675347⟩ = Row106.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 107, at its original length and ordering. -/
theorem checked107 :
    decodePacked ⟨43, 859018017977838588321, 574820147809685915703⟩ = Row107.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 108, at its original length and ordering. -/
theorem checked108 :
    decodePacked ⟨43, 546535811460954902193, 582789415722246549621⟩ = Row108.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 109, at its original length and ordering. -/
theorem checked109 :
    decodePacked ⟨43, 919726047728514178965, 854251466834872020195⟩ = Row109.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 110, at its original length and ordering. -/
theorem checked110 :
    decodePacked ⟨43, 832704513623574993621, 890092183402803092193⟩ = Row110.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 111, at its original length and ordering. -/
theorem checked111 :
    decodePacked ⟨43, 529348843318772856951, 581838280878994691553⟩ = Row111.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

/-- Physical data row 112, at its original length and ordering. -/
theorem checked112 :
    decodePacked ⟨43, 812255612274527399415, 538196119700655477915⟩ = Row112.row := by
  refine row_eq_of_data rfl ?_
  intro b j
  change Fin 44 at j
  cases b <;> fin_cases j <;> rfl

end RFT31.OriginalTernaryPremises.CompactLiteralRoster
