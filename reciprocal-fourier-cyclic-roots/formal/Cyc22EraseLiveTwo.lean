module

public import Cyc22EraseNarrowSizes
public import Cyc22RadialReach

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
open scoped BigOperators Classical
open Cyc22.LengthInterface.Boundary

variable {q : ℂ} {A V : Finset G}

/-- Narrow support configuration after two independent gate actions. -/
@[expose] def Address (A V : Finset G) : Prop :=
  ∃ (i : Narrow.Index) (a b : Gate.Step),
    (∀ x, Gate.act a x ∈ A ↔ x ∈ Narrow.A i) ∧
    (∀ y, Gate.act b y ∈ V ↔ y ∈ Narrow.V i)

theorem at_image (a : Gate.Step) (T S : Finset G)
    (reads : ∀ x, Gate.act a x ∈ T ↔ x ∈ S) : T = Gate.move a S := by
  ext j
  obtain ⟨x, rfl⟩ := (Gate.act a).surjective j
  exact (reads x).trans (Gate.moved a S x).symm

theorem normalized (hq : IsPrimitiveRoot q 22) (src : Live q A V)
    (visit : Address A V) :
    ∃ (i : Narrow.Index) (a b : Gate.Step),
      A = Gate.move a (Narrow.A i) ∧ V = Gate.move b (Narrow.V i) ∧
      IsPrimitiveRoot (q ^ (a.1*b.1).val.val) 22 ∧
      Live (q ^ (a.1*b.1).val.val) (Narrow.A i) (Narrow.V i) ∧
      (Radial (q ^ (a.1*b.1).val.val) (Narrow.A i) (Narrow.V i) ↔ Radial q A V) := by
  obtain ⟨i, a, b, ha, hv⟩ := visit
  have ea := at_image a A _ ha
  have ev := at_image b V _ hv
  obtain ⟨hr, aligned⟩ := Gate.Root.twist hq a b
  obtain ⟨ca, cv⟩ := Narrow.sizes i
  refine ⟨i, a, b, ea, ev, hr, ?_⟩
  rw [ea, ev] at src ⊢
  have prior := (Gate.live_move hr hq aligned ca cv).mpr src
  exact ⟨prior, Flux.Shore.rephase hr hq (Flux.Shore.direct hq a b) prior src⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
end
