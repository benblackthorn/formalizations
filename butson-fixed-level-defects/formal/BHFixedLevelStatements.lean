module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs

/-! Full and dephased defects of the ordinary powers at order five squared. -/

public section

namespace Butson.FixedLevelStatement

variable {I F : Type} [Fintype I] [Field F]

/-- Ordered phase tangents with entries in the specified coefficient field. -/
@[expose] def tangent (f : F →+* ℂ) (H : Matrix I I ℂ) : Set (I × I → F) :=
  {X | ∀ i l : I, i ≠ l →
    (∑ j, (H i j * star (H l j)) * (f (X (i, j)) - f (X (l, j)))) = 0}

/-- Both strips through the same chosen origin are zero. -/
@[expose] def pinned (f : F →+* ℂ) (H : Matrix I I ℂ) (o : I) : Set (I × I → F) :=
  {X | X ∈ tangent f H ∧ (∀ i, X (i, o) = 0) ∧ (∀ j, X (o, j) = 0)}

/-- Both dimensions are taken over the coefficient field of the array. -/
@[expose] noncomputable def defect (f : F →+* ℂ) (H : Matrix I I ℂ) : ℝ :=
  (Module.finrank F (Submodule.span F (tangent f H)) : ℝ)

/-- Dephased defect on the original labels. -/
@[expose] noncomputable def primed (f : F →+* ℂ) (H : Matrix I I ℂ) (o : I) : ℝ :=
  (Module.finrank F (Submodule.span F (pinned f H o)) : ℝ)

end Butson.FixedLevelStatement
