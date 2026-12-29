module

public import RFT41OrdinaryPushout
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical

universe u

open scoped Simplicial

variable {X Y Z : TopCat.{u}}

/-- Topological standard simplex of the chosen dimension. -/
noncomputable abbrev simplexQ (n : ℕ) : TopCat.{u} :=
  SimplexCategory.toTop.obj ⦋n⦌

/-- Rational singular chains of the given degree. -/
noncomputable abbrev cq (X : TopCat.{u}) (n : ℕ) : ModuleCat.{u} ℚ :=
  (chainQ.obj X).X n

/-- The actual degree-n inclusion indexed by the continuous simplex x. -/
noncomputable abbrev cell (n : ℕ) (x : simplexQ.{u} n ⟶ X) : coeffQ.{u} ⟶ cq X n :=
  (TopCat.toSSet.obj X).ιChainComplex (R := coeffQ.{u}) (n := n) (ULift.up x)

variable {M : ModuleCat.{u} ℚ}

/-- Map from the coproduct of coefficient modules defined simplex by simplex. -/
noncomputable abbrev foldCell (n : ℕ) (g : (simplexQ.{u} n ⟶ X) → (coeffQ.{u} ⟶ M)) :
    cq X n ⟶ M :=
  Sigma.desc (f := fun _ : (TopCat.toSSet.obj X) _⦋n⦌ => coeffQ.{u})
    (fun σ => g σ.down)

theorem cell_fold (n : ℕ) (x : simplexQ.{u} n ⟶ X)
    (g : (simplexQ.{u} n ⟶ X) → (coeffQ.{u} ⟶ M)) :
    cell n x ≫ foldCell n g = g x :=
  Sigma.ι_comp_desc (f := fun _ : (TopCat.toSSet.obj X) _⦋n⦌ => coeffQ.{u})
    (fun σ => g σ.down) (ULift.up x)

theorem cell_ext {n : ℕ} {f g : cq X n ⟶ M}
    (h : ∀ x : simplexQ.{u} n ⟶ X, cell n x ≫ f = cell n x ≫ g) : f = g := by
  apply SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj X) (R := coeffQ.{u}) (n := n)
  intro x
  exact h x.down

theorem cell_post (n : ℕ) (x : simplexQ.{u} n ⟶ X) (f : X ⟶ Y) :
    cell n x ≫ (chainQ.map f).f n = cell n (x ≫ f) :=
  SSet.ι_chainComplexMap_f (TopCat.toSSet.obj X) (TopCat.toSSet.obj Y)
    (TopCat.toSSet.map f) coeffQ.{u} (n := n) (ULift.up x)

theorem all_cells {n : ℕ} (N : Submodule ℚ (cq X n))
    (h : ∀ (x : simplexQ.{u} n ⟶ X) (a : coeffQ.{u}), (cell n x).hom a ∈ N)
    (z : cq X n) : z ∈ N := by
  let f : cq X n ⟶ ModuleCat.of ℚ ((cq X n) ⧸ N) := ModuleCat.ofHom N.mkQ
  have he : f = 0 := by
    apply cell_ext
    intro x
    rw [comp_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change N.mkQ ((cell n x).hom a) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact h x a
  have hz : N.mkQ z = 0 :=
    congrArg (fun a : cq X n ⟶ ModuleCat.of ℚ ((cq X n) ⧸ N) => a.hom z) he
  rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
