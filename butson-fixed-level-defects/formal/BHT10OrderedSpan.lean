module

public import BHT10PrimeCore
public import Mathlib.LinearAlgebra.Span.Defs

public section

/- The dimension calculation uses the same ordered rows and the same
   first stripe in both fields. -/
noncomputable section

namespace BHT10.Ordered
open Fourier Rational Physical Butson.LinearDephase
open scoped ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

/-- Coefficient arrays solving the linearized orthogonality equations for all distinct row pairs. -/
@[expose] def equations (σ : K →+* ℂ) (H : Matrix (Axis p) (Axis p) ℂ) :
    Set (Matrix (Axis p) (Axis p) K) :=
  {X | ∀ i k, i ≠ k → (∑ j, H i j * conj (H k j) * (σ (X i j) - σ (X k j))) = 0}

/-- Impose zero velocity on the distinguished row and column of a tangent array. -/
@[expose] def firstCut (σ : K →+* ℂ) (H : Matrix (Axis p) (Axis p) ℂ) (a : Axis p) :
    Set (Matrix (Axis p) (Axis p) K) :=
  {X | X ∈ equations σ H ∧ (∀ i, X i a = 0) ∧ ∀ j, X a j = 0}

/-- Dimension of the full span of row-equation solutions over the chosen field. -/
@[expose] def rank (σ : K →+* ℂ) (H : Matrix (Axis p) (Axis p) ℂ) : ℕ :=
  Module.finrank K ↥(Submodule.span K (equations σ H))

/-- Dimension of the solution span after fixing one row and one column. -/
@[expose] def marked (σ : K →+* ℂ) (H : Matrix (Axis p) (Axis p) ℂ) (a : Axis p) : ℕ :=
  Module.finrank K ↥(Submodule.span K (firstCut σ H a))

theorem real_rows (p : ℕ) [Fact p.Prime] :
    equations Complex.ofRealHom (seed p) = (full p : Set (Grid p)) := rfl

theorem rational_rows (p : ℕ) [Fact p.Prime] :
    equations (Rat.castHom ℂ) (seed p) = (physical p : Set (Board p)) := by
  apply Set.ext
  intro X
  change (∀ i k, i ≠ k → (∑ j, seed p i j * conj (seed p k j) *
    (Rat.castHom ℂ (X i j) - Rat.castHom ℂ (X k j))) = 0) ↔ tangent (liftBoard X)
  have cast (x : ℚ) : ((x : ℝ) : ℂ) = (Rat.castHom ℂ) x :=
    map_ratCast (algebraMap ℝ ℂ) x
  simp only [tangent,row,summand,liftBoard,Matrix.of_apply,cast]

theorem spans (σ : K →+* ℂ) (H : Matrix (Axis p) (Axis p) ℂ)
    (T : Submodule K (Matrix (Axis p) (Axis p) K))
    (he : equations σ H = (T : Set _)) (a : Axis p) :
    Submodule.span K (equations σ H) = T ∧
    Submodule.span K (firstCut σ H a) = T ⊓ anchored K a := by
  let U := T ⊓ anchored K a
  have e : firstCut σ H a = (U : Set _) := by
    unfold firstCut
    rw [he]; rfl
  exact ⟨by rw [he,Submodule.span_eq], by rw [e,Submodule.span_eq]⟩

theorem readout (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    rank Complex.ofRealHom (seed p) = (9*p-3)/2 + gamma (p-1) ∧
    rank (Rat.castHom ℂ) (seed p) = 5*p-1 ∧
    rank (Rat.castHom ℂ) (seed p) + (2*p-5) ≤ rank Complex.ofRealHom (seed p) ∧
    (p = 5 → (marked Complex.ofRealHom (seed p) (false,0),
      marked (Rat.castHom ℂ) (seed p) (false,0)) = (10,5)) := by
  obtain ⟨eR,aR⟩ := spans Complex.ofRealHom (seed p) (full p) (real_rows p) (false,0)
  obtain ⟨eQ,aQ⟩ := spans (Rat.castHom ℂ) (seed p) (physical p) (rational_rows p) (false,0)
  unfold rank marked
  rw [eR,eQ,aR,aQ]
  exact (inversion_core p hp).2.2.2.2

end BHT10.Ordered
