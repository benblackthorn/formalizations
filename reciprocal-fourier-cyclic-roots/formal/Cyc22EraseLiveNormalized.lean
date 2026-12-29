module

import Cyc22EraseLiveLabels
public import Cyc22EraseWallTags
public import Cyc22EraseLiveKeys

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
open scoped BigOperators Classical

attribute [local irreducible] rankTen
open Cyc22.LengthInterface.Boundary
open Split (width)

variable {q : ℂ} {A V : Finset G}

theorem recover_seats (hq : IsPrimitiveRoot q 22) {v : ℕ} (short : width V = 2)
    (hit : (A,V) ∈ motionCell q (2,width A,2,v)) :
    Live q A V ∧ 3 ≤ width A ∧ width A ≤ 5 ∧
      (Split.paired V).card = 2 ∧ (Split.paired A).card = v := by
  obtain ⟨⟨ten,mv⟩,key⟩ := (motion_read hq _).mp hit
  have sharp := sharp_cover hq (A,V) ten
  rw [key, sharp_iff] at sharp
  have room := limits hq ten
  have n : LiveBridge.Narrow q A V := by
    refine ⟨ten,mv,?_,?_,?_⟩
    · rw [← minority_width]; exact room.2.2.2.1
    · rw [← minority_width]; exact room.2.2.2.2.1
    · rw [short]; exact sharp.1.2.1
  have e := (sector n).symm.trans key
  exact ⟨live n, sharp.1.2.1, sharp.1.2.2.1,
    congrArg (fun z : WallTag => z.2.2.1) e, congrArg (fun z : WallTag => z.2.2.2) e⟩

theorem preimage (hq : IsPrimitiveRoot q 22) (src : Live q A V) (a b : Gate.Step) :
    IsPrimitiveRoot (q ^ (a.1*b.1).val.val) 22 ∧
    Live (q ^ (a.1*b.1).val.val) (pullMask a A) (pullMask b V) := by
  obtain ⟨hr, align⟩ := Gate.Root.twist hq a b
  refine ⟨hr, (Gate.live_move hr hq align
    ((pull_card a A).trans src.1) ((pull_card b V).trans src.2.1)).mpr ?_⟩
  rw [← undo_pull a A, ← undo_pull b V]
  exact src

theorem reject_empty (hq : IsPrimitiveRoot q 22)
    (zero : ∀ r : ℂ, IsPrimitiveRoot r 22 → ∀ R C,
      Live r R C → Wide R → EmptyRows R → Columns C → False)
    (short : width V = 2) (hit : (A,V) ∈ motionCell q (2,width A,2,0)) : False := by
  obtain ⟨src,lo,hi,two,no⟩ := recover_seats hq short hit
  obtain ⟨a,d,empty⟩ := no_repeats src.1 no
  obtain ⟨b,cols⟩ := columns short two
  obtain ⟨hr,original⟩ := preimage hq src a b
  refine zero _ hr _ _ original ?_ empty cols
  unfold Wide
  rw [d]
  exact ⟨lo,hi⟩

theorem locate_pivot (hq : IsPrimitiveRoot q 22)
    (one : ∀ r : ℂ, IsPrimitiveRoot r 22 → ∀ R C,
      Live r R C → Wide R → PivotRows R → Columns C →
        ∃ i : Narrow.Index, rowKeys R = Narrow.M i ∧ holes C = Narrow.H i)
    (short : width V = 2) (hit : (A,V) ∈ motionCell q (2,width A,2,1)) :
    Address A V := by
  obtain ⟨src,lo,hi,two,once⟩ := recover_seats hq short hit
  obtain ⟨a,d,rep⟩ := pivot src.1 once
  obtain ⟨b,cols⟩ := columns short two
  obtain ⟨hr,original⟩ := preimage hq src a b
  have wide : Wide (pullMask a A) := by
    unfold Wide
    rw [d]
    exact ⟨lo,hi⟩
  obtain ⟨i,ms,hs⟩ := one _ hr _ _ original wide rep cols
  obtain ⟨rows,columns_read⟩ := read_pair rep cols i ms hs
  refine ⟨i,a,b,?_,?_⟩
  · intro x
    rw [← rows]
    exact (at_pull a A x).symm
  · intro x
    rw [← columns_read]
    exact (at_pull b V x).symm

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
end
