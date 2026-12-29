module

public import BHT1PhysicalRates

import BHT1AxisExchange
import BHT1FixedOnes
import BHT1CompactGroups
import Mathlib.LinearAlgebra.Dimension.Finrank

public section

/- Eliminate the doubled model dimension for the original ordered action
   and its actual cyclic restriction, without a determinant assumption. -/
namespace Butson.TensorScale

open scoped Matrix.Norms.Operator

namespace Micro

/-- Convert Hilbert space coordinates on the infinitesimal directions back to square matrices. -/
noncomputable def unflattenAxes {G : Type*} [Group G]
    {J : Type} [Fintype J] [DecidableEq J]
    (A : G →* Matrix J J ℂ) : ↥(hsAxes A) ≃ₗ[ℝ] ↥(axes A) where
  toFun v := ⟨square v.val, v.property⟩
  invFun x := ⟨flatten x.val, by
    change square (flatten x.val) ∈ axes A
    rw [square_flatten]
    exact x.property⟩
  left_inv v := Subtype.ext (flatten_square v.val)
  right_inv x := Subtype.ext (square_flatten x.val)
  map_add' x y := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    rfl
  map_smul' c x := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    rfl

end Micro

namespace Literal

open Butson.SheetMeasure.Physical (Balanced)

theorem localDim_eq_direct {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {J : Type} [Fintype J] [DecidableEq J]
    (A : G →* Matrix J J ℂ) (ca : ∀ i j, Continuous fun g => A g i j)
    (ones : ∀ g, (A g).mulVec (fun _ => (1 : ℂ)) = fun _ => 1)
    (faithful : Function.Injective A) :
    localDim A = Module.finrank ℝ (Micro.axes A) := by
  have top := Micro.physical_embeddings A ca ones faithful
  exact ((Micro.unflattenAxes (pairAction A)).trans (Micro.exchange A ones top)).finrank_eq

theorem physical_dimensions {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {q : ℕ} [NeZero q] {ξ : ℂ} (H : Matrix I I ℂ)
    (hz : IsPrimitiveRoot ξ q) (ht : ∀ i j, H i j ^ q = 1) (h : Balanced H) :
    let A := action H hz ht h
    let C := cyclic H hz ht h
    localDim (A.comp C.subtype) = Module.finrank ℝ (Micro.axes (A.comp C.subtype)) ∧
    localDim A = Module.finrank ℝ (Micro.axes A) := by
  let A := action H hz ht h
  let C := cyclic H hz ht h
  let : CompactSpace (joint H hz ht h) := joint_compact H hz ht h
  let : CompactSpace ↥C := cyclic_compact H hz ht h
  have ca := action_continuous H hz ht h
  have ha := action_faithful H hz ht h
  have oo := fixed_ones H hz ht h
  refine ⟨localDim_eq_direct (A.comp C.subtype) ?_ ?_ ?_,
    localDim_eq_direct A ca oo ha⟩
  · intro i j
    exact (ca i j).comp (continuous_subtypeVal : Continuous (fun x : ↥C => x.val))
  · intro g
    exact oo g.val
  · intro g k he
    exact Subtype.ext (ha he)

end Literal
end Butson.TensorScale
