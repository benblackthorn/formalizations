module

public import Cyc22PaleyEightNoSpareThreeFootprint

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

namespace ThreeCut

open FiveCut FourCut

theorem pack_member {q : C22ProjectiveRoot} {X Y C D : Keys}
    (x : X.card = 4) (y : Y.card = 4) (e : Disjoint X Y)
    (m : max C.card D.card = 6) (s : C.card+D.card = 9) (i : (C ∩ D).card = 3)
    (h : 0 < loss q (sites (pack X Y,pack C D))) :
    (pack X Y,pack C D) ∈ target q := by
  have hu : (pack X Y).card = 8 := by rw [pack_size,x,y]
  have hv : (pack C D).card = 9 := by rw [pack_size,s]
  have a : majority (pack X Y) = 4 := by rw [← key_majority,pack_even,pack_odd,x,y,max_self]
  have b : doubles (pack X Y) = 0 := by
    rw [← key_inter,pack_even,pack_odd,Finset.disjoint_iff_inter_eq_empty.mp e,
      Finset.card_empty]
  have c : majority (pack C D) = 6 := by rwa [← key_majority,pack_even,pack_odd]
  have d : doubles (pack C D) = 3 := by rwa [← key_inter,pack_even,pack_odd]
  have fits : Fits (pack X Y,pack C D) := by
    change majority (pack X Y) + doubles (pack C D) ≤ (pack C D).card ∧
      doubles (pack X Y) + majority (pack C D) ≤ (pack C D).card
    omega
  rw [target,SevenOne.zeroSix,Finset.mem_filter,positiveSites,Finset.mem_filter]
  exact ⟨⟨mem_shape.mpr ⟨hu,hv⟩,fits,h⟩,a,b,c,d⟩

/-- Every labelled ticket is admitted with the stated signs. -/
theorem member (q : C22ProjectiveRoot) (a : Slot) : mask a ∈ target q := by
  obtain ⟨p,b⟩ := a
  have f := footprint p
  have i := intersection f.sub
  cases b
  · exact pack_member (C := shortKeys p) (D := longKeys p) f.x f.y f.dis
      (by rw [f.d,f.c]; decide) (by rw [f.d,f.c])
      (by rw [Finset.inter_comm,i,f.d]) (present q p false)
  exact pack_member (C := longKeys p) (D := shortKeys p) f.x f.y f.dis
    (by rw [f.c,f.d]; decide) (by rw [f.c,f.d])
    (by rw [i,f.d]) (present q p true)

theorem image_eq (q : C22ProjectiveRoot) : target q = Finset.univ.image mask := by
  ext p
  rw [mem_image_univ_iff_mem_range,Set.mem_range]
  constructor
  · exact fun hp => covered hp
  rintro ⟨a,rfl⟩
  exact member q a

end ThreeCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
