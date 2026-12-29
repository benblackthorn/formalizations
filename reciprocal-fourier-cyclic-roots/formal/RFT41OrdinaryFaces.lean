module

public import RFT41OrdinaryThin
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Fin.SuccPred

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical

universe u

open scoped Simplicial

variable {X Y Z : TopCat.{u}}

/-- Topological face inclusion omitting the selected vertex. -/
noncomputable abbrev coFace (d : ℕ) (i : Fin (d + 2)) :
    simplexQ.{u} d ⟶ simplexQ.{u} (d + 1) :=
  SimplexCategory.toTop.map (SimplexCategory.δ i)

theorem coFace_value (d : ℕ) (i : Fin (d + 2)) (x : simplexQ.{u} d) (j : Fin (d + 2)) :
    coQ (d + 1) (coFace d i x) j = ((lowerQ d x).weights.mapDomain i.succAbove) j :=
  rfl

theorem coFace_thin (d n : ℕ) (r : ℝ) (hr : 0 ≤ r) (i : Fin (d + 2))
    (f : simplexQ.{u} n ⟶ simplexQ.{u} d) (hf : ThinQ d n r f) :
    ThinQ (d + 1) n r (f ≫ coFace d i) := by
  intro x y j
  change |coQ (d + 1) (coFace d i (f x)) j -
    coQ (d + 1) (coFace d i (f y)) j| ≤ r
  rw [coFace_value, coFace_value]
  by_cases h : j ∈ Set.range i.succAbove
  · obtain ⟨a, rfl⟩ := h
    rw [Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective,
      Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective]
    exact hf x y a
  · rw [Finsupp.mapDomain_of_notMem_range _ _ h,
      Finsupp.mapDomain_of_notMem_range _ _ h, sub_self, abs_zero]
    exact hr

theorem mesh_face (d n : ℕ) (r : ℝ) (hr : 0 ≤ r) (i : Fin (d + 2))
    (x : cq (simplexQ.{u} d) n) (hx : x ∈ meshQ d n r) :
    act (coFace d i) n x ∈ meshQ (d + 1) n r := by
  refine mesh_map d n r _ _ ?_ x hx
  intro f hf
  rw [atom_act]
  exact thin_atom (d + 1) n r _ (coFace_thin d n r hr i f hf)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
