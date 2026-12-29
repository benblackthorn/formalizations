module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! From independence of every full-size labelled subset to all subset ranks. -/

public section
noncomputable section

namespace Legendre.Kary.Signed.Laurent.FourierNewton

variable (K : Type*) [Field K] {ι V : Type*}
variable [AddCommGroup V] [Module K V]

/-- Span of the vectors at the chosen labels. -/
@[expose] def labelledSpan (v : ι → V) (s : Finset ι) : Submodule K V :=
  Submodule.span K (Set.range (fun i : s => v i.val))

theorem labelledSpan_mono (v : ι → V) {s t : Finset ι} (h : s ⊆ t) :
    labelledSpan K v s ≤ labelledSpan K v t := by
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i.val, h i.property⟩, rfl⟩

end Legendre.Kary.Signed.Laurent.FourierNewton
