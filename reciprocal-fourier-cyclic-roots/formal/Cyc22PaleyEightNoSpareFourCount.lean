module

import Cyc22PaleyEightNoSpareLayer
public import Cyc22PaleyEightNoSpareFourPositive

import Mathlib.Data.Fintype.Sets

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

namespace FourCut

theorem label_onto {q : C22ProjectiveRoot} {p : Masks} (h : p ∈ slice q) :
    ∃ a : Code, label a = p := by
  obtain ⟨U,V⟩ := p
  obtain ⟨hp,m,n,c⟩ := Finset.mem_filter.mp h
  change majority U = 4 at m
  change doubles U = 0 at n
  change majority V = 7 at c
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
  by_cases v : (keys V 0).card = 7
  · have f : Frame (keys U 0) (keys U 1) (keys V 0) (keys V 1) :=
      ⟨by omega,by omega,e,v,by omega⟩
    obtain ⟨p,x,y,g,d⟩ := exists_tag f live
    refine ⟨(p,true),?_⟩
    change (pack (rowX p) (rowY p),pack (wide p) (thin p)) = (U,V)
    rw [← x,← y,← g,← d,pack_keys,pack_keys]
  have f : Frame (keys U 0) (keys U 1) (keys V 1) (keys V 0) :=
    ⟨by omega,by omega,e,by omega,by omega⟩
  obtain ⟨p,x,y,g,d⟩ := exists_tag f (Holds.swap live)
  refine ⟨(p,false),?_⟩
  change (pack (rowX p) (rowY p),pack (thin p) (wide p)) = (U,V)
  rw [← x,← y,← g,← d,pack_keys,pack_keys]

/-- Ordered, positive eight-by-nine pairs with four and four
disjoint row keys and a seven-key column parity. -/
theorem seven_count (q : C22ProjectiveRoot) :
    ((positiveSites q 8 9).filter fun p =>
      majority p.1 = 4 ∧ doubles p.1 = 0 ∧ majority p.2 = 7).card = 12100 := by
  have eq : slice q = Finset.univ.image label := by
    ext p
    rw [mem_image_univ_iff_mem_range,Set.mem_range]
    constructor
    · intro hp
      obtain ⟨a,e⟩ := label_onto hp
      exact ⟨a,e⟩
    rintro ⟨a,rfl⟩
    exact label_mem q a
  change (slice q).card = _
  rw [eq,Finset.card_image_of_injective _ label_inj,Finset.card_univ,code_card]

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
