module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Closure
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Topology.Separation.Hausdorff

public section

/-! From the actual unitary letters and a common gauge to the trace peak
on any lift whose seed projection lies in their closed generated group.
No product decomposition of the lift and no faithfulness by default. -/

noncomputable section
open scoped ComplexConjugate
namespace Butson.SheetMeasure

variable {D ι : Type*} [Group D] [Fintype ι] [DecidableEq ι]

/-- Subgroup whose matrix action is unitary and fixes the chosen vector. -/
private def goodWords (ρ : D →* Matrix ι ι ℂ) (v : ι → ℂ) : Subgroup D where
  carrier := {g | ρ g * (ρ g).conjTranspose = 1 ∧ (ρ g).mulVec v = v}
  one_mem' := by
    change ρ 1 * (ρ 1).conjTranspose = 1 ∧ (ρ 1).mulVec v = v
    rw [map_one, Matrix.conjTranspose_one, one_mul, Matrix.one_mulVec]
    exact ⟨rfl, rfl⟩
  mul_mem' := by
    intro g h hg hh
    change ρ g * (ρ g).conjTranspose = 1 ∧ (ρ g).mulVec v = v at hg
    change ρ h * (ρ h).conjTranspose = 1 ∧ (ρ h).mulVec v = v at hh
    change ρ (g * h) * (ρ (g * h)).conjTranspose = 1 ∧ (ρ (g * h)).mulVec v = v
    rw [map_mul]
    constructor
    · rw [Matrix.conjTranspose_mul, ← mul_assoc,
        mul_assoc (ρ g) (ρ h) (ρ h).conjTranspose, hh.1, mul_one, hg.1]
    · rw [← Matrix.mulVec_mulVec, hh.2, hg.2]
  inv_mem' := by
    intro g hg
    change ρ g * (ρ g).conjTranspose = 1 ∧ (ρ g).mulVec v = v at hg
    change ρ (g⁻¹) * (ρ (g⁻¹)).conjTranspose = 1 ∧ (ρ (g⁻¹)).mulVec v = v
    have left : ρ (g⁻¹) * ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have adj : (ρ g).conjTranspose = ρ (g⁻¹) := by
      calc
        _ = (ρ (g⁻¹) * ρ g) * (ρ g).conjTranspose := by rw [left, one_mul]
        _ = _ := by rw [mul_assoc, hg.1, mul_one]
    constructor
    · rw [← adj, Matrix.conjTranspose_conjTranspose, adj, left]
    · calc
        _ = (ρ (g⁻¹)).mulVec ((ρ g).mulVec v) := by rw [hg.2]
        _ = v := by rw [Matrix.mulVec_mulVec, left, Matrix.one_mulVec]

variable [TopologicalSpace D]

theorem on_closed_words (ρ : D →* Matrix ι ι ℂ)
    (cρ : Continuous (fun g => ρ g)) (v : ι → ℂ) (S : Set D)
    (letters : ∀ g ∈ S, ρ g * (ρ g).conjTranspose = 1 ∧ (ρ g).mulVec v = v)
    {g : D} (hg : g ∈ closure (Subgroup.closure S : Set D)) :
    ρ g * (ρ g).conjTranspose = 1 ∧ (ρ g).mulVec v = v := by
  have words : Subgroup.closure S ≤ goodWords ρ v := by
    apply (Subgroup.closure_le (k := S) (K := goodWords ρ v)).mpr
    exact fun x hx => letters x hx
  have sub : (Subgroup.closure S : Set D) ⊆ (goodWords ρ v : Set D) := words
  have closed : IsClosed (goodWords ρ v : Set D) := by
    change IsClosed ({x : D | ρ x * (ρ x).conjTranspose = 1} ∩
      {x : D | (ρ x).mulVec v = v})
    have cv : Continuous (fun _ : D => v) := continuous_const
    exact (isClosed_eq (g := fun _ : D => (1 : Matrix ι ι ℂ))
      (cρ.matrix_mul cρ.matrix_conjTranspose) continuous_const).inter
      (isClosed_eq (cρ.matrix_mulVec cv) cv)
  exact closure_minimal sub closed hg

end Butson.SheetMeasure
end
