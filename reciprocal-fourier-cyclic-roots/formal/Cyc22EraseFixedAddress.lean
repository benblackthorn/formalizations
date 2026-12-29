module

public import Cyc22EraseLiveNormalized
public import Cyc22EraseFixedRadial

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Fixed
open scoped BigOperators Classical
open Cyc22.LengthInterface.Boundary

variable {q : ℂ} {X Y : Finset G}

/-- Representation by a fixed support pair under two independent gate actions. -/
@[expose] def Address (X Y : Finset G) : Prop :=
  ∃ (i : Index) (a b : Gate.Step),
    (∀ x, Gate.act a x ∈ X ↔ x ∈ A i) ∧
    (∀ y, Gate.act b y ∈ Y ↔ y ∈ V i)

theorem from_pull (i : Index) (a b : Gate.Step)
    (rows : LiveTwo.pullMask a X = A i) (cols : LiveTwo.pullMask b Y = V i) :
    Address X Y := by
  refine ⟨i, a, b, ?_, ?_⟩
  · intro x
    rw [← rows]
    exact (LiveTwo.at_pull a X x).symm
  · intro y
    rw [← cols]
    exact (LiveTwo.at_pull b Y y).symm

theorem address_iff :
    Address X Y ↔ ∃ (i : Index) (a b : Gate.Step),
      LiveTwo.pullMask a X = A i ∧ LiveTwo.pullMask b Y = V i := by
  constructor
  · rintro ⟨i,a,b,rows,cols⟩
    refine ⟨i,a,b,?_,?_⟩
    · ext x
      exact (LiveTwo.at_pull a X x).trans (rows x)
    · ext y
      exact (LiveTwo.at_pull b Y y).trans (cols y)
  · rintro ⟨i,a,b,rows,cols⟩
    exact from_pull i a b rows cols

theorem physical (hq : IsPrimitiveRoot q 22) (src : Live q X Y) (a b : Gate.Step) :
    IsPrimitiveRoot (q ^ (a.1*b.1).val.val) 22 ∧
    Live (q ^ (a.1*b.1).val.val) (LiveTwo.pullMask a X) (LiveTwo.pullMask b Y) ∧
    (Radial (q ^ (a.1*b.1).val.val) (LiveTwo.pullMask a X) (LiveTwo.pullMask b Y) ↔
      Radial q X Y) := by
  obtain ⟨hr, prior⟩ := LiveTwo.preimage hq src a b
  have moved : Live q (Gate.move a (LiveTwo.pullMask a X))
      (Gate.move b (LiveTwo.pullMask b Y)) := by
    rw [← LiveTwo.undo_pull a X, ← LiveTwo.undo_pull b Y]
    exact src
  have law := Flux.Shore.rephase hr hq (Flux.Shore.direct hq a b) prior moved
  rw [← LiveTwo.undo_pull a X, ← LiveTwo.undo_pull b Y] at law
  exact ⟨hr, prior, law⟩

theorem radial_at (hq : IsPrimitiveRoot q 22) (src : Live q X Y)
    (visit : Address X Y) : Radial q X Y := by
  obtain ⟨i,a,b,rows,cols⟩ := address_iff.mp visit
  obtain ⟨hr, _, law⟩ := physical hq src a b
  exact law.mp (at_labels i rows cols _ hr)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Fixed
end
