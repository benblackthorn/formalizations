module

public import Cyc22EraseLiveShapes
public import Cyc22EraseFixedVisit

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
open scoped BigOperators Classical
open Cyc22.LengthInterface.Boundary
open Split (tag layer in_layer smallBit width)
open LiveTwo (pullMask at_pull rowKeys)

variable {q : ℂ} {X Y : Finset G}

/-- Row reversal followed by translation by one. -/
@[expose] def rowFlip : Gate.Step := (⟨-1,-1,by simp,by simp⟩,1)
/-- Column translation by eleven. -/
@[expose] def colFlip : Gate.Step := (1,11)

theorem row_at : ∀ (b : Bool) (x : Key),
    Gate.act rowFlip (tag b (show Split.Key from x)) =
      tag (!b) (show Split.Key from (1 : Key)-x) := by decide

theorem col_at : ∀ (b : Bool) (x : Key),
    Gate.act colFlip (tag b (show Split.Key from x)) =
      tag (!b) (show Split.Key from x) := by decide

theorem switch_rows (M : Finset Key) :
    pullMask rowFlip (rows M)ᶜ = rows (mirror M) := by
  ext i
  obtain ⟨⟨b,j⟩,rfl⟩ := Split.address.surjective i
  let x : Key := j
  change tag b x ∈ pullMask rowFlip (rows M)ᶜ ↔ tag b x ∈ rows (mirror M)
  erw [at_pull, Finset.mem_compl, row_at, rows_at, rows_at]
  have back : x ∈ mirror M ↔ 1-x ∈ M := by simp [mirror]
  have e : ∀ y : Key, 1-y = 1 ↔ y = 0 := by decide
  cases b
  · change 1-x ∉ insert 0 M ↔ x ∉ insert 1 (mirror M)
    have z : ∀ y : Key, 1-y = 0 ↔ y = 1 := by decide
    simp only [Finset.mem_insert,z x,back]
  · change ¬(1-x ∉ insert 1 M) ↔ x ∈ insert 0 (mirror M)
    simp only [not_not,Finset.mem_insert,e x,back]

theorem switch_cols (Y : Finset G) (b : Bool) :
    layer (pullMask colFlip Yᶜ) b = layer Yᶜ (!b) := by
  ext x
  erw [in_layer,at_pull,col_at,in_layer]

theorem swap (hq : IsPrimitiveRoot q 22) {M : Finset Key}
    (src : Live q (rows M) Y) (col : (layer Y true).card = 4) :
    Live q (rows (mirror M)) (pullMask colFlip Yᶜ) ∧
    (layer (pullMask colFlip Yᶜ) true).card = 4 ∧
    (Split.paired (pullMask colFlip Yᶜ)).card = (Split.paired Y).card := by
  obtain ⟨hr,both,_⟩ := Fixed.both hq src
  obtain ⟨ht,turned⟩ := LiveTwo.preimage hr both rowFlip colFlip
  rw [switch_rows] at turned
  refine ⟨(Gate.Root.same_live ht hq turned.1 turned.2.1).mp turned, ?_, ?_⟩
  · rw [switch_cols]
    exact ((size_eleven src.2.1).2.2 true).trans col
  · have exact_pair : Split.paired (pullMask colFlip Yᶜ) = Split.paired Yᶜ := by
      unfold Split.paired Split.vacant
      rw [switch_cols,switch_cols]
      exact Finset.inter_comm _ _
    rw [exact_pair]
    exact (size_eleven src.2.1).2.1

theorem pivot_normal (hq : IsPrimitiveRoot q 22) (src : Live q X Y)
    (wide : width X = 5) (short : width Y = 4) (one : (Split.paired X).card = 1) :
    ∃ (M : Finset Key) (V : Finset G), Other M ∧ Live q (rows M) V ∧
      (layer V true).card = 4 ∧ (Split.paired V).card = (Split.paired Y).card := by
  obtain ⟨a,row,p⟩ := LiveTwo.pivot src.1 one
  obtain ⟨b,e,_,_,L⟩ := LiveTwo.lift_slots (smallBit Y) 0 1 (by decide)
  obtain ⟨hr,pulled⟩ := LiveTwo.preimage hq src a b
  have placed := (Gate.Root.same_live hr hq pulled.1 pulled.2.1).mp pulled
  have count := (LiveTwo.short_card Y L).trans short
  have kept := LiveTwo.key_card e _ _ (LiveTwo.pair_pull L Y)
  have choices := five_shapes hq placed p (row.trans wide) count
  rw [at_pivot p] at placed
  rcases choices with plain | dual
  · exact ⟨_,_,plain,placed,count,kept⟩
  obtain ⟨other,cols,repeats⟩ := swap hq placed count
  exact ⟨_,_,dual,other,cols,repeats.trans kept⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
end
