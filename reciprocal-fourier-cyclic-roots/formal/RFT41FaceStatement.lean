module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.SetTheory.Cardinal.Finite

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41

open Module

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (L : I → Dual ℂ E) (w : I → ℂ)

/-- Complex span of the labelled forms in the subset. -/
noncomputable abbrev spanRows (J : Finset I) :=
  Submodule.span ℂ (L '' (↑J : Set I))

/-- Nonempty, flat, proper, balanced and connected, with no quotient on the labels. -/
abbrev balancedFlat (J : Finset I) : Prop :=
  J.Nonempty ∧ (∀ i, L i ∈ spanRows L J → i ∈ J) ∧
  finrank ℂ (spanRows L J) < finrank ℂ E ∧ (∑ i ∈ J, w i) = 0 ∧
  ∀ K : Finset I, K ⊆ J → K.Nonempty →
    Disjoint (spanRows L K) (spanRows L (J \ K)) → K = J

/-- A minimally dependent row set spanning a hyperplane in the dual space. -/
abbrev circuit (R : Finset I) : Prop :=
  finrank ℂ (spanRows L R) + 1 = finrank ℂ E ∧
  (∀ a ∈ R, LinearIndependent ℂ (fun i : ↥(R.erase a) => L i.val)) ∧
  ∃ c : I → ℂ, (∃ i ∈ R, c i ≠ 0) ∧ (∀ x, ∑ i ∈ R, c i * L i x = 0)

/-- The witness uses one dependence in both the relation and the equations for v. -/
abbrev nonzeroNormal (R : Finset I) : Prop :=
  ∃ (c : I → ℂ) (u v : E), (∃ i ∈ R, c i ≠ 0) ∧
    (∀ x, ∑ i ∈ R, c i * L i x = 0) ∧ u ≠ 0 ∧ (∀ i ∈ R, L i u = 0) ∧
    (∀ i ∈ R, L i v = w i / c i) ∧ (∑ j ∈ Rᶜ, w j * (L j v / L j u)) ≠ 0

/-- Signed projective inclusion-exclusion on the original forms. -/
noncomputable abbrev signedBeta : ℤ :=
  (-1 : ℤ) ^ (finrank ℂ E - 1) *
    ∑ J : Finset I, (-1 : ℤ) ^ J.card * ((finrank ℂ E : ℤ) - finrank ℂ (spanRows L J))

/-- Coordinate indices for the kernel of the chosen form. -/
abbrev axes (j : I) := Fin (finrank ℂ (LinearMap.ker (L j)))

/-- Kernel coordinate slots and one inverse slot for each form. -/
abbrev slots (j : I) := axes L j ⊕ I

/-- Basis vector of the kernel viewed in the ambient space. -/
noncomputable abbrev direction (j : I) (k : axes L j) : E :=
  (finBasis ℂ (LinearMap.ker (L j)) k : E)

/-- On L_j = 1 choose an origin o. The left slots are the tangent coordinates at o;
the right slots are the reciprocals of all original forms, including the gauge. -/
noncomputable abbrev equations (j : I) (o : E) : slots L j → MvPolynomial (slots L j) ℂ :=
  let x : slots L j → MvPolynomial (slots L j) ℂ := MvPolynomial.X
  Sum.elim
    (fun k => ∑ i, (w i * L i (direction L j k)) • x (Sum.inr i))
    (fun i =>
      (algebraMap ℂ (MvPolynomial (slots L j) ℂ) (L i o) +
        ∑ k : axes L j, L i (direction L j k) • x (Sum.inl k)) *
        x (Sum.inr i) - 1)

/-- The quotient is not replaced by its reduced algebra. -/
abbrev ringOf {J : Type*} (F : J → MvPolynomial J ℂ) :=
  MvPolynomial J ℂ ⧸ Ideal.span (Set.range F)

/-- The polynomial quotient is finite with the indicated complex dimension. -/
abbrev lengthIs {J : Type*} (F : J → MvPolynomial J ℂ) (m : ℤ) : Prop :=
  Module.Finite ℂ (ringOf F) ∧ (finrank ℂ (ringOf F) : ℤ) = m

/-- Common finite length in all normalized patches, including the zero-dimensional case. -/
abbrev criticalLength (m : ℤ) : Prop :=
  ((∃ (j : I) (o : E), L j o = 1) ∨ (finrank ℂ E = 0 ∧ m = 0)) ∧
    ∀ (j : I) (o : E), L j o = 1 → lengthIs (equations L w j o) m

/-- The circuit subtraction is in ℤ, once per labelled flat. -/
abbrev claim : Prop :=
  spanRows L Finset.univ = ⊤ → Function.Injective (fun i => LinearMap.ker (L i)) →
  (∀ i, L i ≠ 0) → (∀ i, w i ≠ 0) → (∑ i, w i) = 0 →
  (∀ R, balancedFlat L w R → circuit L R) →
  (∀ R, balancedFlat L w R → nonzeroNormal L w R) →
  criticalLength L w (signedBeta L - (Nat.card {R : Finset I // balancedFlat L w R} : ℤ))

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41
