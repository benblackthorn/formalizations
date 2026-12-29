module

import Cyc22PaleyEightNoSpareCuts
public import Cyc22PaleyEightNoSpareObstruction

import Mathlib.Data.Finset.Lattice.Lemmas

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

namespace FiveCut

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal} {U V : Shore}

theorem test_signed (w : ChannelsAt q X Y C D A B) (hy : Y.card = 3)
    (e : Disjoint X Y) (r : (X ∪ Y).card = 8)
    (c : max C.card D.card = 7) (d : C.card + D.card = 9) :
    ∃ m t h j, Test Y m t h j := by
  by_cases f : C.card = 7
  · exact test_of_channels w hy e r f (by omega)
  have v : ChannelsAt q X Y D C A (-B) := by
    refine ⟨w.left,?_,?_,?_,?_⟩
    · intro i hi
      exact w.right i (by simpa using hi)
    · simpa only [← sub_eq_add_neg] using w.minus
    · simpa only [sub_neg_eq_add] using w.plus
    exact fun m => w.nontrivial ⟨m.1,neg_eq_zero.mp m.2⟩
  exact test_of_channels v hy e r (by omega) (by omega)

theorem extract (p : (U,V) ∈ positiveSites q 8 9) (h : majority U = 5) :
    ∃ Y m t i j, Test Y m t i j := by
  obtain ⟨hu,hv⟩ := sizes p
  obtain ⟨A,B,w⟩ := witness p
  have k := (direct_profiles p (Or.inl h)).2
  have a := key_total U
  have b := key_majority U
  have s := key_sizes U
  have e : Disjoint (keys U 0) (keys U 1) :=
    Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.card_eq_zero.mp ((key_inter U).trans (by omega)))
  have c := (key_majority V).trans (show majority V = 7 by omega)
  have d := (key_total V).trans hv
  by_cases f : (keys U 1).card = 3
  · exact ⟨_,test_signed w f e (by omega) c d⟩
  have g : (keys U 0).card = 3 := by omega
  exact ⟨_,test_signed w.swap g e.symm (by rw [Finset.union_comm]; omega) c d⟩

end FiveCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
