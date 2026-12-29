module

public import BHC5SignedDet
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Topology.Closure

import Mathlib.Topology.Separation.Hausdorff

public section

/-! The two-point determinant image passes to group words and closure.
This applies to the cyclic or joint generator family. The actual
representation, powered-letter identification and curve remain inputs. -/

noncomputable section
open Filter BHP3Rect
open scoped Topology
namespace Butson.SheetMeasure

variable {D ι : Type*} [Group D] [Fintype ι] [DecidableEq ι]

/-- Subgroup on which the square of the determinant character is trivial. -/
private def signGroup (ρ : D →* Matrix ι ι ℂ) : Subgroup D where
  carrier := {x | (ρ x).det ^ 2 = 1}
  one_mem' := by
    change (ρ 1).det ^ 2 = 1
    rw [map_one, Matrix.det_one, one_pow]
  mul_mem' := by
    intro x y hx hy
    change (ρ x).det ^ 2 = 1 at hx
    change (ρ y).det ^ 2 = 1 at hy
    change (ρ (x * y)).det ^ 2 = 1
    rw [map_mul, Matrix.det_mul, mul_pow, hx, hy, one_mul]
  inv_mem' := by
    intro x hx
    change (ρ x).det ^ 2 = 1 at hx
    change (ρ (x⁻¹)).det ^ 2 = 1
    have h : (ρ (x⁻¹)).det * (ρ x).det = 1 := by
      rw [← Matrix.det_mul, ← map_mul, inv_mul_cancel, map_one, Matrix.det_one]
    have h2 : ((ρ (x⁻¹)).det * (ρ x).det) ^ 2 = 1 := by rw [h, one_pow]
    rw [mul_pow, hx, mul_one] at h2
    exact h2

variable [TopologicalSpace D]

theorem signs_on_closed_words (ρ : D →* Matrix ι ι ℂ)
    (cρ : Continuous (fun x => ρ x)) (S : Set D)
    (letters : ∀ x ∈ S, (ρ x).det ^ 2 = 1) {x : D}
    (mem : x ∈ closure (Subgroup.closure S : Set D)) :
    (ρ x).det ∈ ({1, -1} : Set ℂ) := by
  have words : Subgroup.closure S ≤ signGroup ρ := by
    apply (Subgroup.closure_le (k := S) (K := signGroup ρ)).mpr
    exact fun y hy => letters y hy
  have sub : (Subgroup.closure S : Set D) ⊆ (signGroup ρ : Set D) := words
  have closed : IsClosed (signGroup ρ : Set D) := by
    change IsClosed {y | (ρ y).det ^ 2 = 1}
    exact isClosed_eq (g := fun _ : D => (1 : ℂ)) (cρ.matrix_det.pow 2) continuous_const
  have sq : (ρ x).det ^ 2 = 1 := closure_minimal sub closed mem
  have fac : ((ρ x).det - 1) * ((ρ x).det + 1) = 0 := by
    calc
      _ = (ρ x).det ^ 2 - 1 := by ring
      _ = 0 := by rw [sq, sub_self]
  rcases mul_eq_zero.mp fac with left | right
  · exact Or.inl (sub_eq_zero.mp left)
  · have hm : (ρ x).det - (-1) = 0 := by rw [sub_neg_eq_add]; exact right
    exact Or.inr (sub_eq_zero.mp hm)

end Butson.SheetMeasure
end
