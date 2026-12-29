module

public import RFT41EulerTerms
import Mathlib.LinearAlgebra.Dual.Lemmas

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre Escape Deletion Euler

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)

/-- The chosen form lies outside the span of all remaining forms. -/
abbrev Separated (L : I → Dual ℂ E) (d : I) := L d ∉ rows L (Finset.univ.erase d)

omit [FiniteDimensional ℂ E] in
theorem separates_iff (he : Essential L) :
    Separated L d ↔ rows L (Finset.univ.erase d) ≠ ⊤ := by
  constructor
  · intro h ht
    apply h
    rw [ht]
    exact Submodule.mem_top
  · intro h hi
    apply h
    apply top_unique
    have hu : rows L Finset.univ = ⊤ := he
    rw [← hu]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, _, rfl⟩
    by_cases e : i = d
    · subst i
      exact hi
    · exact row_mem L _ i (Finset.mem_erase.mpr ⟨e, Finset.mem_univ _⟩)

/-- The ambient vector, not an abstract extra parameter or a gauge
kernel assumption, comes from the actual old row span. -/
theorem separate_vector (hd : Separated L d) :
    ∃ v, L d v ≠ 0 ∧ ∀ i, i ≠ d → L i v = 0 := by
  let W := rows L (Finset.univ.erase d)
  have h : ∃ v ∈ W.dualCoannihilator, L d v ≠ 0 := by
    by_contra hc
    apply hd
    have ht : L d ∈ W.dualCoannihilator.dualAnnihilator := by
      exact (Submodule.mem_dualAnnihilator _).mpr fun v hv =>
        Classical.byContradiction fun hne => hc ⟨v, hv, hne⟩
    rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at ht
    exact ht
  obtain ⟨v, hv, hne⟩ := h
  refine ⟨v, hne, fun i hi => ?_⟩
  exact (Submodule.mem_dualCoannihilator v).mp hv _
    (row_mem L _ i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩))

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
