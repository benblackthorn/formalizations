module

public import BHMainPatternSpan
public import Mathlib.Analysis.Complex.Exponential

public section

noncomputable section

namespace BHMain.Pattern
open BHT11Amplify (rational)
open scoped BigOperators ComplexConjugate

/-- Move the complex entry `u` through angle `tx`. -/
@[expose] def perturbed (u : ℂ) (x t : ℝ) : ℂ := u * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))

/-- Orthogonality of two moving rows on an open interval forces cancellation at each frequency. -/
@[expose] def ExtractRow (I : Type) [Fintype I] : Prop :=
  ∀ (u v : I → ℂ) (x y : I → ℝ) (l r : ℝ), l < r →
    (∀ t : ℝ, l < t → t < r →
      (∑ j, perturbed (u j) (x j) t * conj (perturbed (v j) (y j) t)) = 0) →
    ∀ a : ℝ, (∑ j ∈ Finset.univ.filter (fun j => x j - y j = a),
      u j * conj (v j)) = 0

variable {I : Type} [Fintype I]

/-- Every pair of moving rows is orthogonal throughout one nonempty open interval. -/
@[expose] def Straight (H : Matrix I I ℂ) (X : Matrix I I ℝ) : Prop :=
  ∃ l r : ℝ, l < r ∧ ∀ t : ℝ, l < t → t < r →
    ∀ i k : I, i ≠ k →
      (∑ j, perturbed (H i j) (X i j) t * conj (perturbed (H k j) (X k j) t)) = 0

theorem straight_cancels (extract : ExtractRow I)
    {H : Matrix I I ℂ} {X : Matrix I I ℝ} (h : Straight H X) : Cancels H X := by
  obtain ⟨l,r,lt,orth⟩ := h
  intro i k ne
  exact extract (H i) (H k) (X i) (X k) l r lt (fun t hl hr => orth t hl hr i k ne)

theorem straight_span (extract : ExtractRow I) (H : Matrix I I ℂ) :
    Submodule.span ℝ {X : Matrix I I ℝ | Straight H X} ≤ hull H :=
  Submodule.span_le.mpr fun _ h => in_hull (straight_cancels extract h)

theorem straight_bound (extract : ExtractRow I) (H : Matrix I I ℂ) :
    Module.finrank ℝ ↥(Submodule.span ℝ {X : Matrix I I ℝ | Straight H X}) ≤
      rational H := by
  classical
  exact (Submodule.finrank_mono (straight_span extract H)).trans (hull_bound H)

end BHMain.Pattern
