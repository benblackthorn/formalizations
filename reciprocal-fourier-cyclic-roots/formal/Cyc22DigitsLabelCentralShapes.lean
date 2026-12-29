module

public import Cyc22DigitsLabelCentralPuncture
import Mathlib.Data.Fintype.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits.Center

open C22Incidence
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact

variable {U V : Shore} {C D : Keys}

private theorem all_keys (h : (C ∪ D).card + (C ∩ D).card = 11)
    (hz : (C ∩ D).card = 0) : C ∪ D = Finset.univ := by
  apply (Finset.card_eq_iff_eq_univ _).mp
  rw [ZMod.card]
  omega

theorem pattern_of_obstruction (h : Obstruction U V C D) :
    majority U = 8 ∧ bandMinority U = 3 ∧ D.card = 5 ∧ Pattern C D := by
  have p := h.pencil
  rcases h.shapes with ⟨ha,hb,he,hr⟩|⟨ha,hb,_,he,hr⟩
  · rw [ha,hb] at p
    exact False.elim (eliminate_two p he (all_keys h.full hr))
  rw [ha,hb] at p
  refine ⟨ha,hb,he,?_⟩
  rcases hr with hz|hr'
  · have hf := all_keys h.full hz
    exact .inl ⟨hf,Finset.card_eq_zero.mp hz,paint_full p hf he⟩
  · have hh : ((C ∪ D)ᶜ).card = 1 := by
      rw [Finset.card_compl,ZMod.card]
      have hfull := h.full
      omega
    obtain ⟨u,hu⟩ := Finset.card_eq_one.mp hr'
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hh
    have hm : u ∈ C ∩ D := by rw [hu]; exact Finset.mem_singleton_self _
    exact .inr ⟨u,v,hu,hv,paint_hole p he hm hv⟩

/-- Every surviving physical rank obstruction has the same
eight-plus-three row sizes. Both row orientations are retained,
and no row is assumed disjoint from its opposite layer. -/
theorem signed_pattern {q : C22ProjectiveRoot} (hu : U.card = 11) (hv : V.card = 11)
    (hf : Fits (U,V)) (ho : bandMinority U ≤ bandMinority V)
    (hk : (c22OrderedFourierMinor q U V).rank ≤ 9) :
    ∃ X Y C D, Sides U X Y ∧ Sides V C D ∧ X.card = 8 ∧ Y.card = 3 ∧
      D.card = 5 ∧ Pattern C D := by
  obtain ⟨C,D,h⟩ := reduce_loss hu hv hf ho hk
  obtain ⟨ha,hb,hd,hp⟩ := pattern_of_obstruction h
  obtain ⟨X,Y,hxy,hx,hy⟩ := sides U
  exact ⟨X,Y,C,D,hxy,h.cols,hx.trans ha,hy.trans hb,hd,hp⟩

end C22Digits.Center

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
