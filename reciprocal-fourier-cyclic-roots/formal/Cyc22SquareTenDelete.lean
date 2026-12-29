module

public import Cyc22SquareTenNull
public import Cyc22SquareSubsetSix
public import Cyc22EraseFourShoreAffine

public section

open RF.CyclicRootRoles.At22 renaming G → Site22

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Decade
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Direct
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Shore
open Cyc22.LengthInterface.Boundary

variable {q : ℂ} {A V : Finset Site22}

/-- All coordinates here are physical sites, not positions within sorted masks. -/
@[expose] def every (q : ℂ) (A V : Finset Site22) : Prop :=
  ∀ i ∈ V, Mark q A V true i

theorem can_delete (deep : (subFourier q A V).rank + 1 < V.card) :
    every q A V := by
  intro i hi
  refine ⟨hi,(hit_rank q A (V.erase i)).mpr ?_⟩
  have a := restrict_rank q (A := A) (U := A) (show A ⊆ A from fun _ h => h)
    (Finset.erase_subset i V)
  rw [Orbit.block_subFourier, Orbit.block_subFourier] at a
  rw [Finset.card_erase_of_mem hi]
  omega

theorem delete_iff (nonempty : V.Nonempty) :
    every q A V ↔ (subFourier q A V).rank + 1 < V.card := by
  refine ⟨?_,can_delete⟩
  intro e
  obtain ⟨i,hi⟩ := nonempty
  obtain ⟨f,hf,_⟩ := (mark_iff true i).mp (e i hi)
  have nz : ∃ j, f j ≠ 0 := by
    by_contra no
    exact hf.active (funext fun j => by by_contra a; exact no ⟨j,a⟩)
  obtain ⟨j,hj⟩ := nz
  have mem : j ∈ V := by by_contra out; exact hj (hf.off j out)
  obtain ⟨g,hg,_,z⟩ := (mark_iff true j).mp (e j mem)
  exact split_label hf hg j hj z

theorem carried (hq : IsPrimitiveRoot q 22) (a b : Gate.Step) :
    every q A V ↔ every q (Gate.move a A) (Gate.move b V) := by
  constructor
  · intro e i hi
    obtain ⟨j,rfl⟩ := (Gate.act b).surjective i
    exact (mark_move hq a b true j).mp (e j ((Gate.moved b V j).mp hi))
  · intro e j hj
    exact (mark_move hq a b true j).mpr (e _ ((Gate.moved b V j).mpr hj))

/-- Position is the directed row shore: delete an original row, not a column of p. -/
theorem exact_rows (hq : IsPrimitiveRoot q 22) {p : Cell}
    (a : p ∈ admitted 10 10) :
    p ∈ plate q ↔ every q p.2 p.1 := by
  obtain ⟨s,t⟩ := width_cards a
  have n : p.1.Nonempty := Finset.card_pos.mp (by rw [s]; decide)
  have e := turn q p (s.trans t.symm)
  change (subFourier q p.2 p.1).rank = (subFourier q p.1 p.2).rank at e
  have lo := ten_minor hq p a
  rw [Orbit.block_subFourier] at lo
  rw [plate_iff, Orbit.block_subFourier, delete_iff n,e,s]
  exact ⟨fun h => by rw [h.2]; decide,fun h => ⟨a,by omega⟩⟩

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
