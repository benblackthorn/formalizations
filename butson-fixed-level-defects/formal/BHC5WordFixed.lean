module

public import BHC5FirstProjection
public import BHC5OrdinaryTrace

import Mathlib.Topology.Separation.Hausdorff

public section

/-! The complex fixed space of the closed generated group is exactly
the simultaneous system at its generators. Every factor of each tensor
uses the same generator, with no assumption on unitarity or on a field
of descent. -/

noncomputable section
namespace Butson.SheetMeasure.Moments

variable {D ι : Type*} [Group D] [Fintype ι] [DecidableEq ι]

/-- Stabilizer of the chosen vector under the matrix representation. -/
private def stabilizer (A : D →* Matrix ι ι ℂ) (v : ι → ℂ) : Subgroup D where
  carrier := {g | (A g).mulVec v = v}
  one_mem' := by
    change (A 1).mulVec v = v
    rw [map_one, Matrix.one_mulVec]
  mul_mem' := by
    intro x y hx hy
    change (A x).mulVec v = v at hx
    change (A y).mulVec v = v at hy
    change (A (x * y)).mulVec v = v
    rw [map_mul, ← Matrix.mulVec_mulVec, hy, hx]
  inv_mem' := by
    intro x hx
    change (A x).mulVec v = v at hx
    change (A (x⁻¹)).mulVec v = v
    calc
      _ = (A (x⁻¹)).mulVec ((A x).mulVec v) := by rw [hx]
      _ = v := by rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel,
        map_one, Matrix.one_mulVec]

variable [TopologicalSpace D] [IsTopologicalGroup D]

theorem letters_iff (A : D →* Matrix ι ι ℂ)
    (ca : ∀ i j, Continuous fun g => A g i j) (S : Set D)
    (r : ℕ) (v : (Fin r → ι) → ℂ) :
    v ∈ fixed ((tensor r).comp (A.comp (Physical.words S).subtype)) ↔
      ∀ g ∈ S, (tensor r (A g)).mulVec v = v := by
  rw [mem_fixed]
  constructor
  · intro all g hg
    exact all ⟨g, Physical.generator hg⟩
  intro letters
  let U := (tensor r).comp A
  have orbit : Continuous (fun g : D => (U g).mulVec v) := by
    apply continuous_pi
    intro i
    change Continuous (fun g : D =>
      ∑ j : Fin r → ι, (∏ t : Fin r, A g (i t) (j t)) * v j)
    refine continuous_finsetSum Finset.univ
      (f := fun (j : Fin r → ι) g => (∏ t : Fin r, A g (i t) (j t)) * v j) ?_
    intro j _
    exact (continuous_finsetProd Finset.univ (f := fun t g => A g (i t) (j t))
      (fun t _ => ca _ _)).mul continuous_const
  have closed : IsClosed (stabilizer U v : Set D) := by
    change IsClosed {g : D | (U g).mulVec v = v}
    exact isClosed_eq (g := fun _ : D => v) orbit continuous_const
  have sub : S ⊆ stabilizer U v := fun g hg => letters g hg
  have le := Physical.minimal sub closed
  exact fun g => le g.property

end Butson.SheetMeasure.Moments
end
