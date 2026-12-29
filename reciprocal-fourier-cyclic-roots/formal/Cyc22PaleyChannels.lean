module

public import Cyc22PaleySupport
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- Extra majority rows are allowed, with zero coefficients on
precisely those extra rows. The minority coefficient is 1. -/
theorem paley_channels (q : C22ProjectiveRoot) (h y : F) (c b : Bool)
    {X : Keys} (hs : majorKeys y b ⊆ X) :
    ChannelsAt q X {y} (unshift h (colour c)) (unshift h (colour (!c)))
      (paleyWord q h y c b) (unitPulse y) := by
  refine ⟨fun x hx => hs ((paley_support q h y c b x).mp hx),pulse_within y,
    ?_,?_,fun e => pulse_ne y e.2⟩
  · intro r hr
    rw [ft_add,Pi.add_apply,paleyWord,ft_inverseWord,holeWord,ite_eq_left hr,neg_add_cancel]
  · intro r hr
    have hn : r ∉ unshift h (colour c) :=
      fun e => Finset.disjoint_left.mp (colour_hole h c).separate e hr
    rw [ft_sub,Pi.sub_apply,paleyWord,ft_inverseWord,holeWord,
      ite_eq_right hn,ite_eq_left hr,sub_self]

/-- A complete one-minority criterion for any majority of size at most
nine; in particular this does not presuppose positive-site counts. -/
theorem channels_iff_colour (q : C22ProjectiveRoot) {X C D : Keys} {h : F}
    (a : OneHole C D h) (y : F) (hc : X.card ≤ 9) :
    (∃ A B, ChannelsAt q X {y} C D A B) ↔
      ∃ b c, majorKeys y b ⊆ X ∧ C = unshift h (colour c) ∧
        D = unshift h (colour (!c)) := by
  constructor
  · rintro ⟨A,B,v⟩
    obtain ⟨b,c,hs,he,hf⟩ := colours_of_channels a hc v
    refine ⟨b,c,?_,he,hf⟩
    intro x hx
    by_contra hn
    exact major_mem.mp hx (hs (Finset.mem_image.mpr ⟨x,Finset.mem_compl.mpr hn,rfl⟩))
  · rintro ⟨b,c,hs,rfl,rfl⟩
    exact ⟨_,_,paley_channels q h y c b hs⟩

theorem channels_six (q : C22ProjectiveRoot) {X C D : Keys} {h : F}
    (a : OneHole C D h) (y : F) (hc : X.card = 6)
    (v : ∃ A B, ChannelsAt q X {y} C D A B) :
    ∃ b c, X = majorKeys y b ∧ C = unshift h (colour c) ∧
      D = unshift h (colour (!c)) := by
  obtain ⟨b,c,hs,he,hf⟩ := (channels_iff_colour q (X := X) a y (by rw [hc]; decide)).mp v
  exact ⟨b,c,(Finset.eq_of_subset_of_card_le hs
    (by rw [hc,major_size])).symm,he,hf⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
