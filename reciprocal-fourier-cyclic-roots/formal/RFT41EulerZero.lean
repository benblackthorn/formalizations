module

public import RFT41EulerTerms

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre Escape Deletion Euler

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (d : I)

omit [Fintype I] [FiniteDimensional ℂ E] in
/-- A zero row cancels every labelled subset with its d-toggle;
there is no deletion of this zero row. -/
theorem zero_span (hd : L d = 0) (J : Finset (Old d)) :
    rows L (insert d (carry d J)) = rows L (carry d J) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [hd]
      exact Submodule.zero_mem _
    · exact row_mem L _ i hi
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact row_mem L _ i (Finset.mem_insert_of_mem hi)

omit [FiniteDimensional ℂ E] in
theorem zero_term (hd : L d = 0) (J : Finset (Old d)) :
    term L (insert d (carry d J)) = -term L (carry d J) := by
  rw [term, term, Finset.card_insert_of_notMem (carry_omit d J), pow_succ, zero_span d hd]
  ring

omit [FiniteDimensional ℂ E] in
theorem zero_beta (hd : L d = 0) : beta L = 0 := by
  have h := sum_by_label d (term L)
  simp only [zero_term d hd, Finset.sum_neg_distrib, add_neg_cancel] at h
  rw [beta, show projectiveEuler L = 0 from h, mul_zero]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
