module

public import Cyc22EraseLiveTernParts

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators Classical
open Cyc22.LengthInterface.Boundary
open Split (layer width smallBit)

variable {q : ℂ} {X Y : Finset G}

theorem straighten (hq : IsPrimitiveRoot q 22) (live : Live q X Y)
    (a : Aligned X) (col : (layer Y true).card = 4) :
    ∃ (t : Ticket) (U V : Finset G),
      Live q U V ∧ Feed X Y U V ∧ Rows U (portP t) (portR t) ∧
      (layer V true).card = 4 ∧ (Split.paired V).card = (Split.paired Y).card := by
  obtain ⟨i,U,hit,back,s⟩ := facing hq live a
  obtain ⟨n,h⟩ := decoded s
  rcases h with direct|dual
  · exact ⟨(i,n),U,Y,hit,back,as_rows s.middle direct.1 direct.2,col,rfl⟩
  obtain ⟨m,g⟩ := exchange hq hit
  obtain ⟨p,r,c⟩ := opposite U
  exact ⟨(i,n),turn U,turn Y,m,fun v => back (g v),
    as_rows (c.trans s.middle) (p.trans dual.1) (r.trans dual.2),
    (turn_card hit.2.1).trans col,
    (congrArg Finset.card (opposite Y).1).trans (size_eleven hit.2.1).2.1⟩

theorem standard_axes (hq : IsPrimitiveRoot q 22) (live : Live q X Y)
    (wide : width X = 5) (short : width Y = 4) (three : (Split.paired X).card = 3) :
    ∃ (t : Ticket) (U V : Finset G),
      Live q U V ∧ Feed X Y U V ∧ Rows U (portP t) (portR t) ∧
      (layer V true).card = 4 ∧ (Split.paired V).card = (Split.paired Y).card := by
  obtain ⟨a,row,cnt,mid⟩ := choose_axis X wide three
  obtain ⟨b,p,_,_,L'⟩ := LiveTwo.lift_slots (smallBit Y) 0 1 (by decide)
  obtain ⟨hr,hit⟩ := LiveTwo.preimage hq live a b
  have atQ := (Gate.Root.same_live hr hq hit.1 hit.2.1).mp hit
  have size := (LiveTwo.short_card Y L').trans short
  have keep := LiveTwo.key_card p _ _ (LiveTwo.pair_pull L' Y)
  obtain ⟨t,U,V,src,feed,rows,col,reps⟩ :=
    straighten hq atQ ⟨row,cnt,mid,physical_moment hq atQ row size⟩ size
  exact ⟨t,U,V,src,fun h => back_visit (feed h),rows,col,reps.trans keep⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
