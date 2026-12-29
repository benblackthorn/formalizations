module

public import Cyc22DigitsLabelCentralFlatSeedPairs
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Zero bin requirement at colliding residue arguments. -/
abbrev RegularRead (C : Keys) := ∀ s t, Collision C s t → readAt C s = (0,0)

variable {C : Keys} {s t : F}

theorem GenericChart.reverse (h : GenericChart C) : GenericChart (reflected C) := by
  obtain ⟨i,hi⟩ := h
  refine ⟨i,?_⟩
  rcases hi with e|e
  · exact .inr (congrArg reflected e)
  · exact .inl ((congrArg reflected e).trans (reflected_twice _))

theorem GenericChart.pair (h : GenericChart C) (q : C22ProjectiveRoot) : HasPair C := by
  obtain ⟨i,hi⟩ := h
  exact (hi.transport q).mpr ⟨_,_,seed_collision i⟩

theorem GenericChart.conditions (h : GenericChart C) : turn C ≠ 0 ∧ GoodSum C := by
  obtain ⟨i,hi⟩ := h
  rcases hi with e|e
  · rw [e]
    exact ⟨seed_turn i,(seed_good i).1⟩
  · rw [e]
    exact ⟨seed_reflect_turn i,(seed_good i).2⟩

theorem Collision.read_clear (h : Collision C s t) (hg : GoodSum C)
    (hf : fibreAt C s = {s,t}) : readAt C s = (0,0) := by
  classical
  have hn := hole_tones_of_sum h.ordinary hg.1 hg.2
  rw [readAt,hf,Finset.card_pair h.apart,ite_eq_right hn]

theorem GenericChart.regular (h : GenericChart C) : RegularRead C := by
  intro s t k
  exact k.read_clear h.conditions.2 (k.fibre_two h.conditions.1)

/-- Existence and uniqueness are proved separately: the
symmetric-spot identity gives existence; the nonzero turn and
fourth moment determine the unordered pair from it. -/
theorem generic_exact (q : C22ProjectiveRoot) (h : GenericChart C) :
    ∃ s t, Collision C s t ∧
      ∀ x z, Collision C x z → ({x,z} : Keys) = {s,t} := by
  obtain ⟨s,t,hp⟩ := h.pair q
  exact ⟨s,t,hp,fun _ _ => hp.same_pair h.conditions.1⟩

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
