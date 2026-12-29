module

public import RFT41OrdinaryRelativeIso

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical

universe u

open scoped Simplicial

variable {X Y Z : TopCat.{u}}

/-- Induced linear map on singular chains in one degree. -/
noncomputable abbrev act (f : X ⟶ Y) (n : ℕ) : cq X n →ₗ[ℚ] cq Y n :=
  ((chainQ.map f).f n).hom

/-- Singular boundary from the next degree to the chosen degree. -/
noncomputable abbrev bd (X : TopCat.{u}) (n : ℕ) : cq X (n + 1) →ₗ[ℚ] cq X n :=
  ((chainQ.obj X).d (n + 1) n).hom

theorem act_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (v : cq X n) :
    act (f ≫ g) n v = act g n (act f n v) :=
  congrArg (fun a : chainQ.obj X ⟶ chainQ.obj Z => (a.f n).hom v) (chainQ.map_comp f g)

theorem act_id (n : ℕ) (v : cq X n) : act (𝟙 X) n v = v :=
  congrArg (fun a : chainQ.obj X ⟶ chainQ.obj X => (a.f n).hom v) (chainQ.map_id X)

theorem bd_act (f : X ⟶ Y) (n : ℕ) (v : cq X (n + 1)) :
    bd Y n (act f (n + 1) v) = act f n (bd X n v) :=
  map_boundary (chainQ.map f) _ _ v

theorem bd_bd (n : ℕ) (v : cq X (n + 2)) : bd X n (bd X (n + 1) v) = 0 :=
  congrArg (fun a : cq X (n + 2) ⟶ cq X n => a.hom v)
    ((chainQ.obj X).d_comp_d (n + 2) (n + 1) n)

/-- Chain with coefficient one on the specified singular simplex. -/
noncomputable abbrev atom (n : ℕ) (x : simplexQ.{u} n ⟶ X) : cq X n :=
  (cell n x).hom (ULift.up (1 : ℚ))

theorem atom_act (n : ℕ) (x : simplexQ.{u} n ⟶ X) (f : X ⟶ Y) :
    act f n (atom n x) = atom n (x ≫ f) :=
  congrArg (fun a : coeffQ.{u} ⟶ cq Y n => a.hom (ULift.up (1 : ℚ))) (cell_post n x f)

/-- Fundamental simplex chain associated with the identity map. -/
noncomputable abbrev basic (n : ℕ) : cq (simplexQ.{u} n) n := atom n (𝟙 _)

theorem basic_act (n : ℕ) (x : simplexQ.{u} n ⟶ X) :
    act x n (basic n) = atom n x := by
  rw [basic, atom_act, Category.id_comp]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
