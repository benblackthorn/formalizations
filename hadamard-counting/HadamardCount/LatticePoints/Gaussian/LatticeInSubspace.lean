/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.LatticePoints.PenalizedMaximizer.PenalizedMaximizerRational
public import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# The lattice points in a subspace

`latticeInSubspace L V` is `L ∩ V`, as a lattice in `V`. It is discrete, and when the points of `L`
in `V` span `V` it has full rank in `V` and a basis. At a maximizer `B` of the penalized
Gaussian mass the lattice points in the span of `B` span it, so integer coordinates in a
basis enumerate them (`maximizer_latticeInSubspace_basis`).
-/

public section

noncomputable section
open Set Module
open scoped InnerProductSpace
namespace HadamardCount.LatticePoints
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- The points of `L` in `V`, as a submodule of `V`. -/
@[expose]
def latticeInSubspace (L : Submodule ℤ E) (V : Submodule ℝ E) : Submodule ℤ V :=
  L.comap (V.subtype.restrictScalars ℤ)

scoped instance latticeInSubspaceDiscrete (L : Submodule ℤ E) [DiscreteTopology L]
  (V : Submodule ℝ E) :
    DiscreteTopology (latticeInSubspace L V) := by
  let f : latticeInSubspace L V → L := fun x => ⟨x.val.val,x.property⟩
  exact DiscreteTopology.of_continuous_injective (f:=f)
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun v:L => (v:E)) h)))

theorem latticeInSubspace_image (L : Submodule ℤ E) (V : Submodule ℝ E) :
    V.subtype '' (latticeInSubspace L V : Set V) = (L : Set E) ∩ V := by
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨hv,v.property⟩
  · rintro ⟨hL,hV⟩
    exact ⟨⟨x,hV⟩,hL,rfl⟩

theorem latticeInSubspace_isZLattice (L : Submodule ℤ E) [DiscreteTopology L] (V : Submodule ℝ E)
    (hrat : Submodule.span ℝ ((L:Set E) ∩ V)=V) : IsZLattice ℝ (latticeInSubspace L V) := by
  constructor
  let U := Submodule.span ℝ (latticeInSubspace L V : Set V)
  have hmap : U.map V.subtype=V := by
    rw [show U=Submodule.span ℝ _ from rfl,Submodule.map_span,latticeInSubspace_image,hrat]
  apply top_unique
  intro x _
  obtain ⟨y,hy,hyx⟩ := (show (x:E) ∈ U.map V.subtype from hmap.symm ▸ x.property)
  exact (Subtype.ext hyx : y=x) ▸ hy

theorem range_basisIntegerMap (b : Basis (Fin n) ℝ E) :
    Set.range (basisIntegerMap b.equivFunL.symm) = (Submodule.span ℤ (Set.range b) : Set E) := by
  let F := (b.restrictScalars ℤ).equivFun.toEquiv.symm
  have hv (z : Fin n → ℤ) :
      ((F z : Submodule.span ℤ (Set.range b)) : E) = basisIntegerMap b.equivFunL.symm z := by
    change (((b.restrictScalars ℤ).equivFun.symm z : Submodule.span ℤ (Set.range b)) : E) =
      b.equivFun.symm (fun i => (z i:ℝ))
    rw [Basis.equivFun_symm_apply,Basis.equivFun_symm_apply,Submodule.coe_sum]
    simp only [Submodule.coe_smul_of_tower,Basis.restrictScalars_apply,Int.cast_smul_eq_zsmul]
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact (hv z) ▸ (F z).property
  · intro h
    let a : Submodule.span ℤ (Set.range b) := ⟨x,h⟩
    exact ⟨F.symm a,by rw [←hv,F.apply_symm_apply]⟩

/-- Let `L` be a discrete subgroup of a finite-dimensional real inner product space.
If the points of `L` in `V` span `V`, some basis of `V` has integer span `L ∩ V`. -/
theorem exists_latticeInSubspace_basis [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] (V : Submodule ℝ E) (hrat : Submodule.span ℝ ((L:Set E) ∩ V)=V) :
    ∃ (k:ℕ) (b : Basis (Fin k) ℝ V), Submodule.span ℤ (Set.range b)=latticeInSubspace L V := by
  have : IsZLattice ℝ (latticeInSubspace L V) := latticeInSubspace_isZLattice L V hrat
  let z := Module.finBasis ℤ (latticeInSubspace L V)
  exact ⟨_,z.ofZLatticeBasis ℝ (latticeInSubspace L V),z.ofZLatticeBasis_span ℝ _⟩

/-- At a maximizer `B` of the penalized Gaussian mass, some basis `v` of the span of `B` has
integer combinations exactly the lattice points in that span. -/
theorem maximizer_latticeInSubspace_basis [FiniteDimensional ℝ E] (b : Basis (Fin n) ℝ E)
    {s : ℝ} (hs : 0<s) {d : ℕ} (B : Fin d → E)
    (hbest : ∀ C : Fin d → E, penalizedGaussianMass b.equivFunL.symm s C ≤
      penalizedGaussianMass b.equivFunL.symm s B) :
    ∃ (k:ℕ) (v : Basis (Fin k) ℝ (familySpan B)),
      Set.range (fun z => ((basisIntegerMap v.equivFunL.symm z : familySpan B):E)) =
        Set.range (basisIntegerMap b.equivFunL.symm) ∩ (familySpan B : Set E) := by
  let L := Submodule.span ℤ (Set.range b)
  have hr := maximizer_familySpan_rational b.equivFunL.symm hs B hbest
  rw [range_basisIntegerMap] at hr
  obtain ⟨k,v,h⟩ := exists_latticeInSubspace_basis L (familySpan B) hr
  refine ⟨k,v,?_⟩
  change Set.range ( (familySpan B).subtype ∘ (basisIntegerMap v.equivFunL.symm))=_
  rw [Set.range_comp,range_basisIntegerMap,h,latticeInSubspace_image,range_basisIntegerMap]

end HadamardCount.LatticePoints
