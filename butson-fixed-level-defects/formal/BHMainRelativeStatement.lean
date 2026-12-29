module

public import BHT11LevelsStatement
public import Mathlib.RingTheory.RootsOfUnity.Complex

public section

noncomputable section
namespace BHMainRelative
open BHT11Amplify (full rational hadamard)
open BHT11Levels (attainable exceptional)
open scoped Classical ComplexConjugate

/-- All orders at the stated least level. There is no further denominator
    restriction on the full ratio. -/
@[expose] def shares (k : ℕ) : Set ℝ :=
  {x | ∃ (I : Type) (f : Fintype I) (_ne : Nonempty I) (H : Matrix I I ℂ),
    letI := f
    (hadamard H ∧ IsLeast (attainable H) k) ∧
      x = (rational H : ℝ) / (full Complex.ofRealHom H : ℝ)}

/-- Defect over the embedded coefficient field with row `a` and column `b` fixed. -/
@[expose] def cut {I K : Type} [Fintype I] [Field K] (σ : K →+* ℂ)
    (H : Matrix I I ℂ) (a b : I) : ℕ :=
  Module.finrank K ↥(Submodule.span K {X : Matrix I I K |
    (∀ i t, i ≠ t →
      (∑ j, H i j * conj (H t j) * (σ (X i j) - σ (X t j))) = 0) ∧
    (∀ j, X a j = 0) ∧ ∀ i, X i b = 0})

/-- The real denominator must be positive at these same two axes. -/
@[expose] def dephased (k : ℕ) : Set ℝ :=
  {x | ∃ (I : Type) (f : Fintype I) (_ne : Nonempty I) (H : Matrix I I ℂ) (a b : I),
    letI := f
    (hadamard H ∧ IsLeast (attainable H) k) ∧
      0 < (cut Complex.ofRealHom H a b : ℝ) ∧
      x = (cut (Rat.castHom ℂ) H a b : ℝ) / (cut Complex.ofRealHom H a b : ℝ)}

/-- The straight phase path itself, not just its derivative, must stay
    Hadamard on an open interval about zero. -/
@[expose] def smallStraight (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (I : Type) (f : Fintype I) (_ne : Nonempty I) (H : Matrix I I ℂ),
      letI := f
      (hadamard H ∧ IsLeast (attainable H) k) ∧
      (Module.finrank ℝ ↥(Submodule.span ℝ {X : Matrix I I ℝ |
        ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
          hadamard (Matrix.of fun i j =>
            H i j * Complex.exp (Complex.I * (t : ℂ) * (X i j : ℂ)))}) : ℝ) /
        (full Complex.ofRealHom H : ℝ) < ε

/-- Theorem A gives the infima at each level and bounds the span of straight velocities. -/
@[expose] def claim : Prop :=
  ∀ k : ℕ, 0 < k →
    sInf (shares k) = (if exceptional k then 1 else 0) ∧
    (2 ≤ k → sInf (dephased k) = (if exceptional k then 1 else 0)) ∧
    (k = 1 → dephased k = ∅) ∧
    (¬ exceptional k → smallStraight k)

end BHMainRelative
