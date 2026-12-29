module

public import RFCircuitFlat

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape

open Module

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] (L : I → Module.Dual ℂ E)

/-- Span of the selected forms in the escape argument. -/
noncomputable abbrev rows (J : Finset I) :=
  Submodule.span ℂ (L '' (↑J : Set I))

/-- All labels of forms in the selected span belong to the selected set. -/
abbrev FlatRows (J : Finset I) : Prop :=
  ∀ i, L i ∈ rows L J → i ∈ J

/-- Selected row span has dimension below the ambient dimension. -/
abbrev ProperRows (J : Finset I) : Prop :=
  finrank ℂ (rows L J) < finrank ℂ E

/-- For represented labels, a direct sum on two parts means their
spans have zero intersection. No partition is presumed in advance. -/
abbrev ConnectedRows (J : Finset I) : Prop :=
  ∀ K : Finset I, K ⊆ J → K.Nonempty → Disjoint (rows L K) (rows L (J \ K)) → K = J

/-- A linear map fixes the block and kills the remaining rows of the larger set. -/
abbrev IsBlock (R J : Finset I) : Prop :=
  ∃ p : Dual ℂ E →ₗ[ℂ] Dual ℂ E,
    (∀ i ∈ J, p (L i) = L i) ∧ (∀ i ∈ R, i ∉ J → p (L i) = 0)

/-- The forms that vanish at the point are precisely the selected ones. -/
abbrev Incident (u : E) (R : Finset I) : Prop :=
  ∀ i, L i u = 0 ↔ i ∈ R

/-- The point avoids every hyperplane of the labelled arrangement. -/
abbrev Ordinary (z : E) : Prop := ∀ i, L i z ≠ 0

/-- Logarithmic form of the weighted arrangement at the given point. -/
noncomputable abbrev logForm (w : I → ℂ) (z : E) : Dual ℂ E :=
  ∑ i, (w i / L i z) • L i

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem row_mem (J : Finset I) (i : I) (hi : i ∈ J) : L i ∈ rows L J :=
  Submodule.subset_span ⟨i, hi, rfl⟩

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem vanishing {u : E} {R J : Finset I} (hr : Incident L u R) (hj : J ⊆ R) :
    rows L J ≤ LinearMap.ker (Dual.eval ℂ E u) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  exact (hr i).mpr (hj hi)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape
