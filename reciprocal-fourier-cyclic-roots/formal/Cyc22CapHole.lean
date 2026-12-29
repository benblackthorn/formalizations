module

public import Cyc22CapProbe
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Lemmas

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

attribute [local instance] primeFact

/-- Disjoint five-element sets covering every residue except the marked hole. -/
structure OneHole (C D : Keys) (h : F) : Prop where
  even : C.card = 5
  odd : D.card = 5
  separate : Disjoint C D
  all_but : C ∪ D = Finset.univ.erase h

theorem one_hole {V : Shore} (ha : majority V = 5)
    (hb : bandMinority V = 5) (hr : doubles V = 0) :
    ∃ h : F, OneHole (keys V 0) (keys V 1) h := by
  have ht := key_total V
  have hm := key_majority V
  have hs := key_sizes V
  have hi := key_inter V
  have he := (split_numbers V).1
  have hc : ((keys V 0 ∪ keys V 1)ᶜ).card = 1 := by
    rw [Finset.card_compl,ZMod.card]
    omega
  obtain ⟨h,hh⟩ := Finset.card_eq_one.mp hc
  refine ⟨h,by omega,by omega,?_,?_⟩
  · exact Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.card_eq_zero.mp (hi.trans hr))
  · apply Finset.ext
    intro i
    have hk : i ∉ keys V 0 ∪ keys V 1 ↔ i = h := by
      rw [← Finset.mem_compl,hh,Finset.mem_singleton]
    rw [Finset.mem_erase]
    simp only [Finset.mem_univ,and_true,ne_eq,← hk,not_not]

theorem OneHole.cover {C D : Keys} {h : F} (b : OneHole C D h) :
    (C ∪ D).card = 10 := by
  rw [Finset.card_union_of_disjoint b.separate,b.even,b.odd]

theorem OneHole.balanced {C D : Keys} {h : F} (b : OneHole C D h) :
    BalancedSigns (recentre h C) (recentre h D) := by
  have hi : Function.Injective (fun r : F => r-h) := by
    intro i j e
    simpa only [sub_add_cancel] using congrArg (fun k => k+h) e
  constructor
  · rw [recentre,Finset.card_image_of_injective C hi,b.even]
  · rw [recentre,Finset.card_image_of_injective D hi,b.odd]
  · apply Finset.disjoint_left.mpr
    intro i hi' hj'
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi'
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hj'
    exact Finset.disjoint_left.mp b.separate hu ((hi he) ▸ hv)
  · intro he
    obtain ⟨u,hu,hz⟩ := Finset.mem_image.mp he
    have hh : h ∈ C ∪ D := Finset.mem_union.mpr (.inl (sub_eq_zero.mp hz ▸ hu))
    rw [b.all_but] at hh
    exact Finset.notMem_erase h _ hh

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
