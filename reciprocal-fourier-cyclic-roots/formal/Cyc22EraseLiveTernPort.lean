module

public import Cyc22EraseLiveTernStraight

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators Classical
open Split (layer width)
open Deck (face faces Fields retained repeats complete)

variable {q : ℂ} {X Y : Finset G}

theorem orient (hq : IsPrimitiveRoot q 22) (live : Live q X Y)
    (wide : width X = 5) (short : width Y = 4) (three : (Split.paired X).card = 3) :
    ∃ (U V : Finset G) (t : Ticket) (i j : Fin 4) (d : Key),
      Live q U V ∧ Feed X Y U V ∧ Rows U (portP t) (portR t) ∧
        Fields V (face i) ((face j).scale d) ∧
      d ≠ 0 ∧ repeats (face i) ((face j).scale d) = (Split.paired Y).card ∧
      Trial (portP t) (portR t) (face i) ((face j).scale d) := by
  obtain ⟨t,U,Z,src,back,rows,size,keep⟩ := standard_axes hq live wide short three
  obtain ⟨i,V,hit,feed,rep,col,e,zero⟩ := one_face hq src size
  have left : (layer U true).card = 5 := (congrArg Finset.card rows.left).trans
    (cut_facts t).2.2.1
  have triple := (congrArg Finset.card rows.doubles).trans (cut_facts t).2.2.2
  have meet := (meeting hq hit left col triple).symm.trans zero
  have cv : (layer Vᶜ false).card = 4 := ((size_eleven hit.2.1).2.2 true).trans col
  obtain ⟨j,d,nz,g⟩ := Deck.complete _ cv meet
  have f : Fields V (face i) ((face j).scale d) := ⟨e,g⟩
  exact ⟨U,V,t,i,j,d,hit,fun h => back (feed h),rows,f,nz,
    (retained f).trans (rep.trans keep),trial hq hit rows f (faces i)⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
