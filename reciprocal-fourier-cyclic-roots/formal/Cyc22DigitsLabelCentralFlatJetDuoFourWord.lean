module

public import Cyc22DigitsLabelCentralFlatJetDuoFourMeans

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

variable {u v h k : F} {N : Keys} {q : C22ProjectiveRoot}
  {y t : Labels} {A B : Signal}

/-- The two allowed means may depend on the fixed rows y,
columns u,v,h,k,N, q, and even A,B. They cannot depend on
which triple was erased from the four zero positions. -/
abbrev MeanPair (q : C22ProjectiveRoot) (y : Labels) (u v h k : F)
    (N : Keys) (A B : Signal) :=
  ∃ d e : F, ∀ t : Labels, Clean t → DuoAt q y t u v h k N A B →
    mean t = d ∨ mean t = e

theorem saturated_of_pair (ht : Clean t) (w : DuoAt q y t u v h k N A B)
    (hm : MeanPair q y u v h k N A B) : live A = (Sites t)ᶜ := by
  ext x
  rw [live_mem]
  refine ⟨w.left x,?_⟩
  intro hx hz
  obtain ⟨hW,hw⟩ := four_omissions ht w hx hz
  obtain ⟨d,e,hp⟩ := hm
  have hs : fourMeans (insert x (Sites t)) ⊆ ({d,e} : Keys) := by
    intro a ha
    obtain ⟨t',ht',rfl,w'⟩ := every_drop hW hw w ha
    rw [Finset.mem_insert,Finset.mem_singleton]
    exact hp t' ht' w'
  have hc := Finset.card_le_card hs
  have hh := Finset.card_insert_le d ({e} : Keys)
  rw [means_size hW] at hc
  rw [Finset.card_singleton] at hh
  omega

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
