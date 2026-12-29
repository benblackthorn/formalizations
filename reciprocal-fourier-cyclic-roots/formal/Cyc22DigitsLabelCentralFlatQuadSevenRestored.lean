module

public import Cyc22DigitsLabelCentralFlatQuadSevenSeat

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Sixth

variable {q : C22ProjectiveRoot} {Y T D J : Keys} {A B : Signal} {p : Masks}
  {b c : Bool} {U V : Shore}

open Unwind

variable {a d x w u v : F} {s t : Seat} {S : Finset Seat}

theorem Seat.in_edges (s : Seat) (b c : Bool) (x w : F)
    (ha : a ∈ allowed s.wideRow) (hd : d ∈ allowed (!s.wideRow)) :
    (b,c,x,w,a,d) ∈ s.edges := by
  simp only [Seat.edges,Finset.mem_product,Finset.mem_univ,true_and]
  exact ⟨ha,hd⟩

theorem Seat.normal (h : s.contains Y T D J) (b c : Bool) :
    face b c Y T D J ∈ s.output := by
  obtain ⟨x,a,w,d,ha,hd,rfl,rfl,rfl,rfl⟩ := h
  exact Finset.mem_image.mpr
    ⟨(false,b,c,x,w,a,d),Finset.mem_product.mpr
      ⟨Finset.mem_univ false,s.in_edges b c x w ha hd⟩,rfl⟩

theorem Seat.reflected (h : s.contains T Y J D) (b c : Bool) :
    face b c Y T D J ∈ s.output := by
  obtain ⟨x,a,w,d,ha,hd,rfl,rfl,rfl,rfl⟩ := h
  refine Finset.mem_image.mpr
    ⟨(true,!b,!c,x,w,a,d),Finset.mem_product.mpr
      ⟨Finset.mem_univ true,s.in_edges (!b) (!c) x w ha hd⟩,?_⟩
  change other (face (!b) (!c) _ _ _ _) = _
  rw [face_swap]
  cases b <;> cases c <;> rfl

theorem reversed (h : printed S T Y J D) : printed S Y T D J := by
  obtain ⟨s,hs,h⟩ := h
  exact ⟨s,hs,h.elim Or.inr Or.inl⟩

theorem narrow_upper (h : Covers S q) (hc : S.card ≤ 49) : Upper q := by
  apply le_trans _ (Seat.family S hc)
  apply Finset.card_le_card
  intro p hp
  obtain ⟨b,c,Y,T,D,J,f,hsing,rfl⟩ := enter hp
  obtain ⟨s,hs,hpair⟩ := h f hsing
  refine Finset.mem_biUnion.mpr ⟨s,hs,?_⟩
  exact hpair.elim (fun h => Seat.normal h b c) (fun h => Seat.reflected h b c)

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
