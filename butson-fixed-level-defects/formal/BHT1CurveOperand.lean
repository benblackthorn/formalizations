module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

public section

/- Matrix-set operand only. No subgroup, chart, closure or submodule witness. -/
namespace Butson.TensorScale.Curve

open Filter
open scoped Topology Matrix.Norms.Operator

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]

/-- Derivatives at zero of curves through the identity staying locally in the specified set. -/
@[expose] def velocities (S : Set (Matrix J J ℂ)) : Set (Matrix J J ℂ) :=
  {X | ∃ γ : ℝ → Matrix J J ℂ, γ 0 = 1 ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ S) ∧ HasDerivAt γ X 0}

/-- Dimension of the real linear span of the curve velocities. -/
@[expose] noncomputable def dimension (S : Set (Matrix J J ℂ)) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (velocities S))

end Butson.TensorScale.Curve
