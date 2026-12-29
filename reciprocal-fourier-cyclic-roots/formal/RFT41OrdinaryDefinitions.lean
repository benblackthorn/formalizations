module

public import RFT41FaceStatement
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Module.ULift
public import Mathlib.AlgebraicTopology.SingularHomology.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

section
open Module CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Classical

universe u

/-- The rational coefficient object in the universe of the space. -/
noncomputable abbrev coeffQ : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)

/-- Rational singular homology functor in the given degree. -/
noncomputable abbrev rational (q : ℕ) : TopCat.{u} ⥤ ModuleCat.{u} ℚ :=
  (singularHomologyFunctor.{u} (ModuleCat.{u} ℚ) q).obj coeffQ.{u}

variable (X : Type u) [TopologicalSpace X]

/-- Rational homology group of the space at the given degree. -/
noncomputable abbrev groupQ (q : ℕ) : ModuleCat.{u} ℚ :=
  (rational.{u} q).obj (TopCat.of X)

/-- Enforced on every space whose ordinary characteristic is used. -/
abbrev Tame : Prop :=
  (∀ q, FiniteDimensional ℚ (groupQ X q)) ∧
  ∃ m : ℕ, ∀ q, m ≤ q → Subsingleton (groupQ X q)

/-- Unreduced rational singular homology, not a cell-count definition. -/
noncomputable abbrev ordChi : ℤ :=
  GradedObject.eulerChar (ComplexShape.down ℕ) (groupQ X)

end

open Module
open scoped Classical

open scoped LinearAlgebra.Projectivization

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : I → Dual ℂ E) (j : I)

/-- The projective complement of these actual hyperplanes. -/
abbrev complement : Set (ℙ ℂ E) := {p | ∀ i, L i p.rep ≠ 0}

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
