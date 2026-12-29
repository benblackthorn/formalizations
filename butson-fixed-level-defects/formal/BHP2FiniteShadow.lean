module

public import BHP2ClosedGraph

public section

namespace BHP2Finite

/-- Operators with a representative in a fixed finite group form a finite
    closed subgroup, even when the codomain is merely a monoid. -/
theorem finite_shadow {G J R W : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T1Space G] [Group J] [Finite J] [Monoid R]
    (read : G →* R) (faithful : Function.Injective read)
    (model : J →* R) (letters : W → G)
    (lift : ∀ w, ∃ g : J, read (letters w) = model g) :
    Finite ↥((Subgroup.closure (Set.range letters)).topologicalClosure) := by
  let K : Subgroup G :=
    { carrier := {x | ∃ g : J, read x = model g}
      one_mem' := ⟨1, by rw [map_one, map_one]⟩
      mul_mem' := by
        rintro x y ⟨g, hg⟩ ⟨h, hh⟩
        exact ⟨g*h, by rw [map_mul, map_mul, hg, hh]⟩
      inv_mem' := by
        rintro x ⟨g, hg⟩
        refine ⟨g⁻¹, ?_⟩
        calc
          read x⁻¹ = read x⁻¹ * (model g * model g⁻¹) := by
            rw [← map_mul, mul_inv_cancel, map_one, mul_one]
          _ = model g⁻¹ := by
            rw [← hg, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] }
  have rep (x : K) : ∃ g : J, read x.val = model g := x.property
  let f := fun x => Classical.choose (rep x)
  have hf (x : K) : read x.val = model (f x) := Classical.choose_spec (rep x)
  have inj : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    apply faithful
    rw [hf, hf, eq]
  let : Finite K := Finite.of_injective f inj
  have inc : (Subgroup.closure (Set.range letters)).topologicalClosure ≤ K := by
    apply Subgroup.topologicalClosure_minimal
    · apply (Subgroup.closure_le _).mpr
      rintro _ ⟨w, rfl⟩
      exact lift w
    · exact Set.Finite.isClosed (Set.finite_def.mpr ⟨Fintype.ofFinite K⟩)
  apply Finite.of_injective (fun x : (Subgroup.closure (Set.range letters)).topologicalClosure =>
    (⟨x.val, inc x.property⟩ : K))
  intro x y h
  exact Subtype.ext (congrArg (fun z : K => z.val) h)

end BHP2Finite
