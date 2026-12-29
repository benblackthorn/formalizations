module

public import Cyc22PaleyHole
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {C D X : Keys} {h y : F} {A B : Signal}

private theorem spike_ne (a : OneHole C D h) (hc : X.card ≤ 9)
    (v : ChannelsAt q X {y} C D A B) : B y ≠ 0 := by
  intro hy
  have hb : B = 0 := by
    funext i
    change B i = 0
    by_contra hn
    have e := Finset.mem_singleton.mp (v.right i hn)
    exact hn (e.symm ▸ hy)
  have hsize : max X.card ({y} : Keys).card ≤ (C ∪ D).card := by
    rw [a.cover,Finset.card_singleton]
    omega
  exact v.nontrivial (zero_if_one_slice v.left v.right v.plus v.minus hsize (.inr hb))

/-- The entire omitted set uses the same centre, and both frequency
keys use the same missing column h. No rank or sign census. -/
theorem colours_of_channels (a : OneHole C D h) (hc : X.card ≤ 9)
    (v : ChannelsAt q X {y} C D A B) :
    ∃ b c, reflectKeys y Xᶜ ⊆ colour b ∧
      C = unshift h (colour c) ∧ D = unshift h (colour (!c)) := by
  let T := reflectKeys y Xᶜ
  let G := spectrum (c22ActualCRTPrimeRoot q) (recentre h C) (recentre h D)
  have hw := c22ActualCRTPrimeRoot_isPrimitiveRoot q
  have he (t : F) (ht : t ∈ T) : B y * capWave q (h*y) * G t = ft q A h := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
    exact v.hole_value a (Finset.mem_compl.mp hx)
  have hg (t : F) (ht : t ∈ T) (u : F) (hu : u ∈ T) : G t = G u :=
    mul_left_cancel₀ (mul_ne_zero (spike_ne a hc v) (capWave_ne q _))
      ((he t ht).trans (he u hu).symm)
  have hs : 1 < T.card := by
    rw [show T = reflectKeys y Xᶜ from rfl,reflect_card,key_compl]
    omega
  obtain ⟨t,ht,u,hu,hne⟩ := Finset.one_lt_card.mp hs
  obtain ⟨⟨c,hc'⟩,hn⟩ := signs_of_collision hw a.balanced hne (hg t ht u hu)
  obtain ⟨b,hb⟩ := colour_cover t hn
  refine ⟨b,c,fun i hi => colour_test b t hb i (sign_fibre hw a.balanced (hg t ht i hi)),?_,?_⟩
  · rw [← hc',unshift_recentre]
  · rw [← a.other_colour hc',unshift_recentre]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
