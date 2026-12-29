module

public import BHP9GridPaths

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

public section

/- Conjugate paths in the source group, not just velocities in the ambient
   matrix space. The basepoint is always the same group identity. -/
noncomputable section
namespace BHP9.Packing

private theorem velocity_sum {J : Type} [Fintype J]
    (f : J → ℝ → ℂ) (D : J → ℂ) (h : ∀ j, HasStrictDerivAt (f j) (D j) 0) :
    HasStrictDerivAt (fun t => ∑ j, f j t) (∑ j, D j) 0 := by
  have all (s : Finset J) :
      HasStrictDerivAt (fun t => ∑ j ∈ s, f j t) (∑ j ∈ s, D j) 0 := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact hasStrictDerivAt_const (c := (0 : ℂ)) (x := (0 : ℝ))
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (h j).add ih
  exact all Finset.univ

variable {G J : Type} [Group G] [Fintype J] [DecidableEq J]

theorem transported (A : G →* Matrix J J ℂ) (w : G) {Y : Matrix J J ℂ}
    (h : Velocity A Y) : Velocity A (A w * Y * A (w⁻¹)) := by
  obtain ⟨γ,hγ,hD⟩ := h
  have left (i j : J) : HasStrictDerivAt (fun t => (A w * A (γ t)) i j) ((A w * Y) i j) 0 := by
    simp only [Matrix.mul_apply]
    exact velocity_sum (fun k t => A w i k * A (γ t) k j) (fun k => A w i k * Y k j)
      (fun k => HasStrictDerivAt.const_mul (A w i k) (hD k j))
  refine ⟨fun t => w * γ t * w⁻¹, by simp only [hγ,mul_one,mul_inv_cancel], ?_⟩
  intro i j
  simp only [map_mul]
  have dr := velocity_sum (fun k t => (A w * A (γ t)) i k * A (w⁻¹) k j)
    (fun k => (A w * Y) i k * A (w⁻¹) k j)
    (fun k => (left i k).mul_const (A (w⁻¹) k j))
  simpa only [Matrix.mul_apply] using dr

end BHP9.Packing
end
