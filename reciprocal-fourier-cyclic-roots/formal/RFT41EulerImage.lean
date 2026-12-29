module

public import RFT41EulerMove

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre Escape Deletion Euler

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (d : I)

/-- Span of the retained subset together with the omitted form. -/
noncomputable abbrev seen (L : I → Dual ℂ E) (d : I) (J : Finset (Old d)) :=
  rows L (insert d (carry d J))

/-- Distinguished form as a member of the enlarged span. -/
noncomputable abbrev marked (L : I → Dual ℂ E) (d : I) (J : Finset (Old d)) :
    seen L d J :=
  ⟨L d, row_mem L _ d (Finset.mem_insert_self _ _)⟩

/-- Restriction to the wall on the enlarged row span. -/
noncomputable abbrev readSpan (L : I → Dual ℂ E) (d : I) (J : Finset (Old d)) :=
  (traceMap L d).domRestrict (seen L d J)

omit [Fintype I] [FiniteDimensional ℂ E] in
theorem trace_span (J : Finset (Old d)) :
    LinearMap.range (readSpan L d J) = rows (sliced L d) J := by
  have h : seen L d J ≤ (rows (sliced L d) J).comap (traceMap L d) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    rcases Finset.mem_insert.mp hi with hi | hi
    · subst i
      change traceMap L d (L d) ∈ rows (sliced L d) J
      rw [trace_new]
      exact Submodule.zero_mem _
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      exact row_mem (sliced L d) J j hj
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    exact h f.property
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    have hmem : L i.val ∈ seen L d J :=
      row_mem L _ _ (Finset.mem_insert_of_mem (carried d J i hi))
    exact ⟨⟨L i.val, hmem⟩, rfl⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
