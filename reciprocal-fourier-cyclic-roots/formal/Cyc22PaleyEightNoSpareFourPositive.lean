module

import Cyc22PaleyEightNoSpareLayer
public import Cyc22PaleyEightNoSpareFourInjective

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

/-- The physical, ordered slice. No parent deletion is taken here. -/
abbrev slice (q : C22ProjectiveRoot) :=
  (positiveSites q 8 9).filter fun p =>
    majority p.1 = 4 ∧ doubles p.1 = 0 ∧ majority p.2 = 7

variable {q : C22ProjectiveRoot} {X Y C D : Keys}

theorem packed_live (x : X.card = 4) (y : Y.card = 4) (e : Disjoint X Y)
    (maxv : max C.card D.card = 7) (addv : C.card + D.card = 9)
    (h : Holds q X Y C D) : (pack X Y,pack C D) ∈ slice q := by
  have hu : (pack X Y).card = 8 := by rw [pack_size,x,y]
  have hv : (pack C D).card = 9 := (pack_size _ _).trans addv
  have m : majority (pack X Y) = 4 := by
    rw [← key_majority,pack_even,pack_odd,x,y,max_self]
  have n : doubles (pack X Y) = 0 := by
    rw [← key_inter,pack_even,pack_odd,Finset.disjoint_iff_inter_eq_empty.mp e,
      Finset.card_empty]
  have c : majority (pack C D) = 7 := by
    rwa [← key_majority,pack_even,pack_odd]
  obtain ⟨A,B,w⟩ := h
  have s : On q (pack X Y) (pack C D) A B := by
    simpa only [On,pack_even,pack_odd] using w
  have u := split_numbers (pack C D)
  have fits : Fits (pack X Y,pack C D) := by
    change majority (pack X Y) + doubles (pack C D) ≤ (pack C D).card ∧
      doubles (pack X Y) + majority (pack C D) ≤ (pack C D).card
    omega
  rw [slice,Finset.mem_filter,positiveSites,Finset.mem_filter]
  exact ⟨⟨mem_shape.mpr ⟨hu,hv⟩,fits,positive_of_channels (q := q)
    (U := pack X Y) (V := pack C D) (A := A) (B := B) s⟩,m,n,c⟩

theorem label_mem (q : C22ProjectiveRoot) (a : Code) : label a ∈ slice q := by
  obtain ⟨p,b⟩ := a
  have f := tagged_frame p
  have w := tagged_holds q p
  cases b
  · exact packed_live f.x f.y f.dis
      (by rw [f.d,f.c]; decide) (by rw [f.d,f.c]) (Holds.swap w)
  exact packed_live f.x f.y f.dis
    (by rw [f.c,f.d]; decide) (by rw [f.c,f.d]) w

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
