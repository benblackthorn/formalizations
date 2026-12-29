module

public import Cyc22PaleyRestoration
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- Include the zero argument explicitly. The two nonzero sign
values need not even be proved distinct for the upper bound. -/
theorem three_values (q : C22ProjectiveRoot) (c : Bool) (y : F)
    {S : Keys} (hs : S.card = 5) :
    ∃ x ∈ S, ∃ u ∈ S, x ≠ u ∧
      signedWave q (colour c) (colour (!c)) (y-x) =
      signedWave q (colour c) (colour (!c)) (y-u) := by
  classical
  let f (x : F) := signedWave q (colour c) (colour (!c)) (y-x)
  let E : Finset ℂ := {f y,colourValue q c false,colourValue q c true}
  have he : S.image f ⊆ E := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
    by_cases hx : y-x = 0
    · have h := sub_eq_zero.mp hx
      rw [← h]
      exact Finset.mem_insert_self _ _
    obtain ⟨b,hb⟩ := colour_cover _ hx
    have hf : f x = colourValue q c b := (spectrum_eq_iff q c b _).mpr hb
    rw [hf]
    cases b <;> simp [E]
  have hc : E.card ≤ 3 := Finset.card_le_three
  have hl := (Finset.card_le_card he).trans hc
  exact Finset.exists_ne_map_eq_of_card_image_lt
    (show (S.image f).card < S.card by omega)

theorem forced_column {q : C22ProjectiveRoot} {C D X : Keys} {y z l : F} {c : Bool}
    {A B : Signal} (a : TwoHoles C D z l) (b : NormalCompletion C D z l c)
    (hx : X.card = 6) (v : ChannelsAt q X {y} C D A B) :
    ft q A l = ft q B l := by
  have hs : (Xᶜ).card = 5 := by rw [key_compl,hx]
  obtain ⟨x,hi,u,hj,hn,he⟩ := three_values q c y hs
  apply missing_relation a v (Finset.mem_compl.mp hi) (Finset.mem_compl.mp hj) hn
  rw [b.2.2.2,b.2.2.1,recentre_unshift,recentre_unshift]
  exact he

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
