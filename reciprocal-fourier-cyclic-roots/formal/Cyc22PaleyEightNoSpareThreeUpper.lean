module

import Cyc22PaleyEightNoSpareLayer
public import Cyc22PaleyEightNoSpareThreeTicket

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace ThreeCut

open FiveCut FourCut

theorem covered {q : C22ProjectiveRoot} {p : Masks} (h : p ∈ target q) :
    ∃ a : Slot, mask a = p := by
  obtain ⟨U,V⟩ := p
  obtain ⟨hp,m,n,c,g⟩ := Finset.mem_filter.mp h
  change majority U = 4 at m
  change doubles U = 0 at n
  change majority V = 6 at c
  change doubles V = 3 at g
  have r := key_total U
  have s := key_majority U
  have t := key_total V
  have b := key_majority V
  obtain ⟨hu,hv⟩ := sizes hp
  have e : Disjoint (keys U 0) (keys U 1) :=
    Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.card_eq_zero.mp ((key_inter U).trans n))
  obtain ⟨A,B,w⟩ := witness hp
  have live : Holds q (keys U 0) (keys U 1) (keys V 0) (keys V 1) := ⟨A,B,w⟩
  have ij := (key_inter V).trans g
  by_cases v : (keys V 0).card = 6
  · have f : Panels (keys U 0) (keys U 1) (keys V 0) (keys V 1) :=
      ⟨by omega,by omega,e,v,by omega,short_sub ij (by omega)⟩
    obtain ⟨p,x,y,l,d⟩ := name_ticket f live
    refine ⟨(p,true),?_⟩
    change (pack (evenRow p) (oddRow p),pack (longKeys p) (shortKeys p)) = (U,V)
    rw [← x,← y,← l,← d,pack_keys,pack_keys]
  have ji : (keys V 1 ∩ keys V 0).card = 3 := by rw [Finset.inter_comm,ij]
  have f : Panels (keys U 0) (keys U 1) (keys V 1) (keys V 0) :=
    ⟨by omega,by omega,e,by omega,by omega,short_sub ji (by omega)⟩
  obtain ⟨p,x,y,l,d⟩ := name_ticket f (Holds.swap live)
  refine ⟨(p,false),?_⟩
  change (pack (evenRow p) (oddRow p),pack (shortKeys p) (longKeys p)) = (U,V)
  rw [← x,← y,← l,← d,pack_keys,pack_keys]

end ThreeCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
