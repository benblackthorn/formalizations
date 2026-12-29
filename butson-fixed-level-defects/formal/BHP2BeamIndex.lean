module

public import BHP2ClosedGraph
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.GroupTheory.Index

public section

namespace BHP2Finite.Frame
variable {G H : Type*} [Group G] [Group H]
variable [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G]

theorem single_closed [Finite G] (g : G) :
    (Subgroup.closure ({g} : Set G)).topologicalClosure = Subgroup.zpowers g := by
  rw [← Subgroup.zpowers_eq_closure]
  refine le_antisymm ?_ (Subgroup.zpowers g).le_topologicalClosure
  apply (Subgroup.zpowers g).topologicalClosure_minimal le_rfl
  exact Set.Finite.isClosed (Set.finite_def.mpr ⟨Fintype.ofFinite ↥(Subgroup.zpowers g)⟩)

/-- Restrict to the closed cyclic subgroup only after fixing the common ambient
    group. Images of inverse generators have the same integer powers. -/
theorem carry [Finite H] (e : G ≃* H) (g : G) (h : H) (image : e g = h⁻¹) :
    let C := (Subgroup.closure ({g} : Set G)).topologicalClosure
    Finite G ∧ Finite ↥C ∧ C.map (e : G →* H) = Subgroup.zpowers h ∧
      C.index = (Subgroup.zpowers h).index := by
  intro C
  let : Finite G := Finite.of_injective e e.injective
  have transported : C.map (e : G →* H) = Subgroup.zpowers h := by
    change ((Subgroup.closure ({g} : Set G)).topologicalClosure).map _ = _
    rw [single_closed, MonoidHom.map_zpowers]
    change Subgroup.zpowers (e g) = _
    rw [image, Subgroup.zpowers_inv]
  refine ⟨inferInstance, inferInstance, transported, ?_⟩
  rw [← transported]
  exact (Subgroup.index_map_equiv C e).symm

end BHP2Finite.Frame
