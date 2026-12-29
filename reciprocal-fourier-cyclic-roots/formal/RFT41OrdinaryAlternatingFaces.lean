module

public import RFT41OrdinaryFaces

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical

universe u

open scoped Simplicial

variable {X Y Z : TopCat.{u}}

variable (n : ℕ)

theorem face_row :
    cell (n + 1) (𝟙 (simplexQ.{u} (n + 1))) ≫ (chainQ.obj (simplexQ (n + 1))).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • cell n (coFace n i ≫ 𝟙 _) :=
  SSet.ιChainComplex_d (TopCat.toSSet.obj (simplexQ.{u} (n + 1))) coeffQ.{u}
    (n := n) (ULift.up (𝟙 _))

/-- Evaluate a rational module homomorphism at the lifted scalar one. -/
noncomputable abbrev evalOne (M : ModuleCat.{u} ℚ) : (coeffQ.{u} ⟶ M) →+ M where
  toFun f := f.hom (ULift.up (1 : ℚ))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem generated_boundary (N : Submodule ℚ (cq (simplexQ.{u} (n + 1)) n))
    (h : ∀ i : Fin (n + 2), atom n (coFace n i) ∈ N) :
    bd (simplexQ (n + 1)) n (basic (n + 1)) ∈ N := by
  let M := cq (simplexQ.{u} (n + 1)) n
  have e := congrArg (evalOne M) (face_row.{u} n)
  rw [map_sum] at e
  change evalOne M (cell (n + 1) (𝟙 (simplexQ.{u} (n + 1))) ≫
    (chainQ.obj (simplexQ (n + 1))).d (n + 1) n) ∈ N
  rw [e]
  apply N.sum_mem
  intro i _
  rw [map_zsmul, Category.comp_id]
  exact N.toAddSubgroup.zsmul_mem (h i) _

theorem refined_boundary (h : Raising.{u}) (r : ℝ) (hr : 0 ≤ r)
    (hx : refineOp h (simplexQ n) n (basic n) ∈ meshQ n n r) :
    refineOp h (simplexQ (n + 1)) n (bd (simplexQ (n + 1)) n (basic (n + 1))) ∈
      meshQ (n + 1) n r := by
  let D := simplexQ.{u} (n + 1)
  refine generated_boundary n ((meshQ (n + 1) n r).comap (refineOp h D n)) ?_
  intro i
  change refineOp h D n (atom n (coFace n i)) ∈ meshQ (n + 1) n r
  rw [refine_atom]
  exact mesh_face n n r hr i _ hx

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
