module

public import RFT41OrdinaryOnChains

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical

universe u

open scoped Simplicial

variable {X Y Z : TopCat.{u}}

theorem atom_scalar (n : ℕ) (x : simplexQ.{u} n ⟶ X) (a : coeffQ.{u}) :
    ((a : ULift.{u} ℚ).down : ℚ) • atom n x = (cell n x).hom a := by
  have h : (a : ULift.{u} ℚ).down • (ULift.up (1 : ℚ) : coeffQ.{u}) = a := by
    apply ULift.ext
    exact mul_one _
  rw [atom, ← map_smul, h]

theorem all_atoms {n : ℕ} (N : Submodule ℚ (cq X n))
    (h : ∀ x : simplexQ.{u} n ⟶ X, atom n x ∈ N) (z : cq X n) : z ∈ N := by
  refine all_cells N ?_ z
  intro x a
  rw [← atom_scalar]
  exact N.smul_mem _ (h x)

variable {n : ℕ} {M : Type u} [AddCommGroup M] [Module ℚ M]

theorem atom_ext {f g : cq X n →ₗ[ℚ] M}
    (h : ∀ x : simplexQ.{u} n ⟶ X, f (atom n x) = g (atom n x)) : f = g := by
  apply LinearMap.ext
  intro z
  have hz := all_atoms (X := X) (n := n) (LinearMap.ker (f - g))
    (fun x => (LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h x)))) z
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp hz)

/-- Rational linear map taking the lifted unit to the given vector. -/
noncomputable abbrev cap (v : M) : coeffQ.{u} ⟶ ModuleCat.of ℚ M :=
  ModuleCat.ofHom (show ULift.{u} ℚ →ₗ[ℚ] M from
    { toFun := fun a => a.down • v
      map_add' := fun a b => add_smul a.down b.down v
      map_smul' := fun a b => mul_smul a b.down v })

/-- Linear extension of simplex values to rational singular chains. -/
noncomputable abbrev extend (n : ℕ) (g : (simplexQ.{u} n ⟶ X) → M) :
    cq X n →ₗ[ℚ] M :=
  (foldCell n (M := ModuleCat.of ℚ M) (fun x => cap (g x))).hom

theorem extend_atom (g : (simplexQ.{u} n ⟶ X) → M) (x : simplexQ.{u} n ⟶ X) :
    extend n g (atom n x) = g x := by
  have h := cell_fold n x (M := ModuleCat.of ℚ M) (fun y => cap (g y))
  exact (congrArg (fun a : coeffQ.{u} ⟶ ModuleCat.of ℚ M =>
    a.hom (ULift.up (1 : ℚ))) h).trans (one_smul ℚ (g x))

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
