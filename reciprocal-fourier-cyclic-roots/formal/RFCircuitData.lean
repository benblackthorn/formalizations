module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit

/-- One of the printed labelled flats. The single-label deletions express
minimal dependence. The other global flats play no role in this local step. -/
structure Circuit (I E : Type*) [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] where
  /-- Labelled complex linear forms of the circuit arrangement. -/
  ell : I → Module.Dual ℂ E
  /-- Complex weight of each arrangement label. -/
  w : I → ℂ
  w_ne : ∀ i, w i ≠ 0
  total : ∑ i, w i = 0
  /-- Set of distinguished circuit labels. -/
  R : Finset I
  balance : ∑ i ∈ R, w i = 0
  flat : ∀ j, ell j ∈ Submodule.span ℂ (ell '' (↑R : Set I)) → j ∈ R
  rank : Module.finrank ℂ (Submodule.span ℂ (ell '' (↑R : Set I))) + 1 =
    Module.finrank ℂ E
  deletion : ∀ j ∈ R, LinearIndependent ℂ (fun i : ↥(R.erase j) => ell i.val)
  /-- Coefficients of the labelled circuit relation. -/
  c : I → ℂ
  some_coeff : ∃ i ∈ R, c i ≠ 0
  relation : ∀ x, ∑ i ∈ R, c i * ell i x = 0

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] (D : Circuit I E)

/-- Span of the linear forms on the circuit. -/
noncomputable abbrev Circuit.spanRows :=
  Submodule.span ℂ (D.ell '' (↑D.R : Set I))

/-- The vector is in the common kernel of the circuit forms. -/
abbrev Circuit.common (u : E) : Prop := ∀ i ∈ D.R, D.ell i u = 0

/-- The circuit forms evaluate to weights divided by relation coefficients. -/
abbrev Circuit.solves (v : E) : Prop := ∀ i ∈ D.R, D.ell i v = D.w i / D.c i

/-- Weighted sum of directional ratios over labels off the circuit. -/
noncomputable abbrev Circuit.normal (u v : E) : ℂ :=
  ∑ j ∈ D.Rᶜ, D.w j * (D.ell j v / D.ell j u)

theorem Circuit.outside_balance : ∑ j ∈ D.Rᶜ, D.w j = 0 := by
  have h := Finset.sum_add_sum_compl D.R D.w
  rwa [D.balance, D.total, zero_add] at h

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit
