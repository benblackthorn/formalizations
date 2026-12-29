module

public import Cyc22EraseLiveTwinLists

public section

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
  renaming K → Rim

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
open scoped BigOperators Classical
open Cyc22.LengthInterface.Boundary
open Split (layer width smallBit)
open LiveTwo (pullMask)
open Tern (wheel Feed frame row_move pull_compl
  back_visit exchange turn turn_card)

variable {q : ℂ} {X Y : Finset G}

theorem face_row (hq : IsPrimitiveRoot q 22) (src : Live q X Y) (two : (Split.paired X).card = 2)
    {ap : Bool} (smallSet : Tern.small X true = (basis ap).keys)
    (mom : RowMoment (layer X true) (layer Xᶜ false)) :
    ∃ (i : Rim) (U : Finset G), Live q U Y ∧ Feed X Y U Y ∧
      (Split.paired U).card = 2 ∧ Tern.small U true = (core i).keys ∧ wheel U = (order i).keys := by
  obtain ⟨i,direct|other⟩ := select src.1 two smallSet mom
  · exact ⟨i,X,src,id,two,direct⟩
  obtain ⟨a,p,L,map⟩ := frame true (-1) 0 (by decide)
  obtain ⟨hit,feed⟩ := row_move hq src a
  have neg (x : Key) : p x = -x := by rw [map,neg_one_mul,add_zero]
  refine ⟨i,pullMask a X,hit,feed,(LiveTwo.key_card p _ _ (LiveTwo.pair_pull L X)).trans two,?_,?_⟩
  · ext x
    have read : x ∈ Tern.small (pullMask a X) true ↔ p x ∈ Tern.small X true := by
      unfold Tern.small
      erw [Finset.mem_sdiff,Finset.mem_sdiff,LiveTwo.layer_pull L,LiveTwo.pair_pull L]
      exact Iff.rfl
    erw [read,neg,other.1,Tern.at_mirror]
    exact Iff.rfl
  · ext x
    have read : x ∈ wheel (pullMask a X) ↔ p x ∈ wheel X := by
      unfold wheel
      rw [pull_compl]
      exact Finset.mem_union.trans ((or_congr (LiveTwo.pair_pull L X x)
        (LiveTwo.pair_pull L Xᶜ x)).trans Finset.mem_union.symm)
    erw [read,neg,other.2,Tern.at_mirror]
    exact Iff.rfl

theorem labeled (hq : IsPrimitiveRoot q 22) (src : Live q X Y)
    (wide : width X = 5) (short : width Y = 4) (two : (Split.paired X).card = 2) :
    ∃ (t : Slot) (U V : Finset G), Live q U V ∧ Feed X Y U V ∧ Shape U (table t) ∧
      (layer V true).card = 4 ∧ (Split.paired V).card = (Split.paired Y).card := by
  obtain ⟨a,ap,row,cnt,mid⟩ := choose_axis X wide two
  obtain ⟨b,p,_,_,L⟩ := LiveTwo.lift_slots (smallBit Y) 0 1 (by decide)
  obtain ⟨hr,hit⟩ := LiveTwo.preimage hq src a b
  have atQ := (Gate.Root.same_live hr hq hit.1 hit.2.1).mp hit
  have size := (LiveTwo.short_card Y L).trans short
  have keep := LiveTwo.key_card p _ _ (LiveTwo.pair_pull L Y)
  obtain ⟨i,U,live,feed,sz,coreEq,orderEq⟩ :=
    face_row hq atQ cnt mid (physical_moment hq atQ row size)
  obtain ⟨n,g⟩ := decoded sz orderEq
  have m : Tern.small U true = (table (i,n)).m.keys := coreEq.trans (middle (i,n)).symm
  rcases g with direct|dual
  · exact ⟨(i,n),U,pullMask b Y,live,fun z => back_visit (feed z),
      ⟨direct.1,direct.2,m⟩,size,keep⟩
  obtain ⟨moved,back⟩ := exchange hq live
  obtain ⟨l,r,c⟩ := Tern.opposite U
  exact ⟨(i,n),turn U,turn (pullMask b Y),moved,fun z => back_visit (feed (back z)),
    ⟨l.trans dual.1,r.trans dual.2,c.trans m⟩,(turn_card live.2.1).trans size,
    (congrArg Finset.card (Tern.opposite (pullMask b Y)).1).trans
      ((size_eleven live.2.1).2.1.trans keep)⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
end
