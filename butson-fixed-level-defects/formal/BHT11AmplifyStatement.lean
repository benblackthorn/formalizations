module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.Span.Defs

public section

noncomputable section
namespace BHT11Amplify
open scoped ComplexConjugate

variable {I J : Type}

/-- Tensor product with the first matrix on the outer indices. -/
@[expose] def product (K : Matrix I I ℂ) (H : Matrix J J ℂ) : Matrix (I × J) (I × J) ℂ :=
  Matrix.of fun i j => K i.1 j.1 * H i.2 j.2

variable [Fintype I]

/-- Unit-modulus entries and mutually orthogonal rows of squared norm equal to the order. -/
@[expose] def hadamard (A : Matrix I I ℂ) : Prop :=
  (∀ i j, A i j * conj (A i j) = 1) ∧
  (∀ i, (∑ j, A i j * conj (A i j)) = (Fintype.card I : ℂ)) ∧
  ∀ i k, i ≠ k → (∑ j, A i j * conj (A k j)) = 0

/-- Dimension of the full tangent span over a field embedded in the complex numbers. -/
@[expose] def full {F : Type} [Field F] (σ : F →+* ℂ) (A : Matrix I I ℂ) : ℕ :=
  Module.finrank F ↥(Submodule.span F {X : Matrix I I F |
    ∀ i k, i ≠ k →
      (∑ j, A i j * conj (A k j) * (σ (X i j) - σ (X k j))) = 0})

/-- Full dimension of the rational phase solutions. -/
@[expose] def rational (A : Matrix I I ℂ) : ℕ := full (Rat.castHom ℂ) A

/-- Excess of the real tangent dimension over the rational one. -/
@[expose] def gap (A : Matrix I I ℂ) : ℕ := full Complex.ofRealHom A - rational A

/-- The tensor gap dominates the sum of each factor's gap times the other's rational dimension. -/
@[expose] def statement : Prop :=
  ∀ {S T : Type} [Fintype S] [Fintype T] [Nonempty S] [Nonempty T]
    (K : Matrix S S ℂ) (H : Matrix T T ℂ),
    hadamard K → hadamard H →
    gap (product K H) ≥ rational K * gap H + rational H * gap K

end BHT11Amplify
