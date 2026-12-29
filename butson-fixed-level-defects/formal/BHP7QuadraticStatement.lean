module

public import Mathlib.Data.Fintype.Prod
public import BHOcticDigits
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RingTheory.RootsOfUnity.Complex

public section

open scoped Butson.DisplayNumerals

noncomputable section

namespace BHP7Quadratic
open scoped ComplexConjugate

/-- Physical row or column label in a tensor product of orders `m` and six. -/
abbrev Axis (m : ℕ) := Fin m × Fin 6
/-- Six-by-six array of exponents modulo eight. -/
abbrev Table := Fin 6 → Fin 6 → ZMod 8

/-- Primitive eighth root with argument `π/4`. -/
@[expose] def literalRoot : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (8 : ℕ))

/-- The order-six matrix of equation (1) obtained from its exponents. -/
@[expose] def six : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j => literalRoot ^ (table i j).val

variable {m : ℕ}

/-- Entries are signs and the row Gram is `mI`. -/
@[expose] def realHadamard (K : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ i j, K i j = 1 ∨ K i j = -1) ∧
  ∀ i k, (∑ j, K i j * K k j) = if i = k then (m : ℝ) else 0

/-- Tensor a real matrix with the order-six eighth-root seed. -/
@[expose] def product (K : Matrix (Fin m) (Fin m) ℝ) : Matrix (Axis m) (Axis m) ℂ :=
  Matrix.of fun i j => (K i.1 j.1 : ℂ) * six i.2 j.2

/-- Positive root orders attainable by row and column phase changes. -/
@[expose] def attainable (A : Matrix (Axis m) (Axis m) ℂ) : Set ℕ :=
  {k | 0 < k ∧ ∃ r c : Axis m → ℂ,
    (∀ i, r i * conj (r i) = 1) ∧ (∀ j, c j * conj (c j) = 1) ∧
    ∀ i j, (r i * A i j * c j)^k = 1}

variable {F : Type} [Field F]

/-- Linearized row equations for phase velocities over the embedded field. -/
@[expose] def equations (σ : F →+* ℂ) (A : Matrix (Axis m) (Axis m) ℂ) :
    Set (Matrix (Axis m) (Axis m) F) :=
  {X | ∀ i k, i ≠ k →
    (∑ j, A i j * conj (A k j) * (σ (X i j) - σ (X k j))) = 0}

/-- Dimension of the full phase space of solutions before dephasing. -/
@[expose] def full (σ : F →+* ℂ) (A : Matrix (Axis m) (Axis m) ℂ) : ℕ :=
  Module.finrank F ↥(Submodule.span F (equations σ A))

/-- Dimension after requiring zero velocity on the two marked axes. -/
@[expose] def marked (σ : F →+* ℂ) (A : Matrix (Axis m) (Axis m) ℂ) (a : Axis m) : ℕ :=
  Module.finrank F ↥(Submodule.span F {X : Matrix (Axis m) (Axis m) F |
    X ∈ equations σ A ∧ (∀ i, X i a = 0) ∧ ∀ j, X a j = 0})

/-- Least level, dephased dimensions and the quadratic gap of the full defects. -/
@[expose] def conclusion (K : Matrix (Fin m) (Fin m) ℝ) (a : Axis m) : Prop :=
  let A := product K
  let N := Fintype.card (Axis m)
  IsLeast (attainable A) 8 ∧ N = 6*m ∧
  marked Complex.ofRealHom A a = 10*m^2 - 7*m + 1 ∧
  marked (Rat.castHom ℂ) A a = 7*m^2 - 7*m + 1 ∧
  N^2 = 12 * (full Complex.ofRealHom A - full (Rat.castHom ℂ) A)

/-- General real tensor factors and the existence of dyadic examples for the same formulas. -/
@[expose] def statement : Prop :=
  (∀ (m : ℕ) (hm : 0 < m) (K : Matrix (Fin m) (Fin m) ℝ),
    realHadamard K → conclusion K (⟨0,hm⟩,0)) ∧
  ∀ r : ℕ, ∃ K : Matrix (Fin (2^r)) (Fin (2^r)) ℝ,
    realHadamard K ∧ conclusion K (0,0)

end BHP7Quadratic
