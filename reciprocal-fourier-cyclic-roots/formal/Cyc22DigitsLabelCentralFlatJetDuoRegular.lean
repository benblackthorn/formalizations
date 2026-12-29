module

public import Cyc22DigitsLabelCentralFlatJetDuoInverse

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

/-- Standard configuration with unit marks and gap sites six and eight. -/
abbrev upright := core 0 1 (-1) 6 8 {0,2,9}

variable {z : Fin 4}

theorem turn_core (z : Fin 4) (u v h k : F) (N : Keys) :
    Same (core z u v h k N) (core z u v k h N) :=
  ⟨rfl,rfl,rfl,Finset.pair_comm _ _,rfl⟩

theorem flip_core (z : Fin 4) (u v h k : F) (N : Keys) :
    Same (core z u v h k N) (core z v u h k N) :=
  ⟨rfl,rfl,Finset.pair_comm _ _,rfl,rfl⟩

theorem forward_regular (q : C22ProjectiveRoot) (m : Duo 1 (-1) h k N)
    (hc : N.card = 3) (he : (core z 1 (-1) h k N).Silent) (hf : forwards (h+k)) :
    Covered (core z 1 (-1) h k N) upright := by
  rcases admitted m hf with ha|ha
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := listed_only z ha N m hc he
    exact (into_same _).cover
  have ht := turn_core z 1 (-1) h k N
  have hs := (ht.silent q (core_clean _ m) (core_clean _ m.turn)).mp he
  obtain ⟨rfl,rfl,rfl,rfl⟩ := listed_only z ha N m.turn hc hs
  exact ht.cover

/-- The reflection acts on both doubles, both holes and
all negative singletons. Swapping the written order of
the reflected double pair costs no extra sign or factor. -/
theorem reflected_regular (q : C22ProjectiveRoot) (m : Duo 1 (-1) h k N)
    (hc : N.card = 3) (he : (core z 1 (-1) h k N).Silent) :
    Covered (core z 1 (-1) h k N) upright := by
  rcases reflection (h+k) (slope_gate m hc he).1 with hf|hf
  · exact forward_regular q m hc he hf
  have hn : (-1 : F) ≠ 0 := by decide
  have hm := move_duo 0 hn m
  obtain ⟨hs,ht⟩ := rekey_column 0 hn he
  have hz : (changeKeys 0 (-1) N).card = 3 :=
    (Finset.card_image_of_injective N (change_inj 0 hn)).trans hc
  simp only [changeKey,zero_add,neg_one_mul,neg_neg] at hm hs ht
  have hw := flip_core z (-1) 1 (-h) (-k) (changeKeys 0 (-1) N)
  have hh := (hw.silent q (core_clean _ hm) (core_clean _ hm.rev)).mp hs
  have hr : forwards (-h+ -k) := by rw [show -h+ -k = -(h+k) by ring]; exact hf
  exact ht.trans (hw.cover.trans (forward_regular q hm.rev hz hh hr))

theorem regular_core (q : C22ProjectiveRoot) (m : Duo u v h k N)
    (hc : N.card = 3) (he : (core z u v h k N).Silent) :
    Covered (core z u v h k N) upright := by
  obtain ⟨r,d,hd,hu,hv⟩ := start_poles m.uv
  have hm := move_duo r hd m
  obtain ⟨hs,ht⟩ := rekey_column r hd he
  have hz : (changeKeys r d N).card = 3 :=
    (Finset.card_image_of_injective N (change_inj r hd)).trans hc
  rw [hu,hv] at hm hs ht
  exact ht.trans (reflected_regular q hm hz hs)

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
