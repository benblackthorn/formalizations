module

public import RFT41OrdinaryAtom

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical

universe u

open scoped Simplicial

variable {X Y Z : TopCat.{u}}

/-- One arbitrary chain per standard simplex. The induced family of
operators on all spaces is automatically natural for postcomposition. -/
abbrev Raising := ∀ n : ℕ, cq (simplexQ.{u} n) (n + 1)

/-- Raise chain degree by transporting a fixed model chain along each simplex. -/
noncomputable abbrev grow (n : ℕ) (r : cq (simplexQ.{u} n) (n + 1))
    (X : TopCat.{u}) : cq X n →ₗ[ℚ] cq X (n + 1) :=
  extend n (fun x => act x (n + 1) r)

theorem grow_atom (n : ℕ) (r : cq (simplexQ.{u} n) (n + 1)) (x : simplexQ.{u} n ⟶ X) :
    grow n r X (atom n x) = act x (n + 1) r :=
  extend_atom (fun y => act y (n + 1) r) x

theorem grow_basic (n : ℕ) (r : cq (simplexQ.{u} n) (n + 1)) :
    grow n r (simplexQ n) (basic n) = r := by
  rw [basic, grow_atom, act_id]

theorem grow_act (n : ℕ) (r : cq (simplexQ.{u} n) (n + 1))
    (f : X ⟶ Y) (x : cq X n) :
    grow n r Y (act f n x) = act f (n + 1) (grow n r X x) := by
  suffices (grow n r Y).comp (act f n) = (act f (n + 1)).comp (grow n r X) from
    DFunLike.congr_fun this x
  apply atom_ext
  intro a
  rw [LinearMap.comp_apply, LinearMap.comp_apply, atom_act, grow_atom, grow_atom, act_comp]

/-- Identity with the lower-degree boundary correction in positive degrees. -/
@[expose] noncomputable def before (h : Raising.{u}) (X : TopCat.{u}) :
    ∀ n : ℕ, cq X n →ₗ[ℚ] cq X n := fun n =>
  match n with
  | 0 => LinearMap.id
  | n + 1 => LinearMap.id + (grow n (h n) X).comp (bd X n)

/-- Refinement endomorphism obtained by adding the two boundary corrections. -/
noncomputable abbrev refineOp (h : Raising.{u}) (X : TopCat.{u}) (n : ℕ) :
    cq X n →ₗ[ℚ] cq X n :=
  before h X n + (bd X n).comp (grow n (h n) X)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
