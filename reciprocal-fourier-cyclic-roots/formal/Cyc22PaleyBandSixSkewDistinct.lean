module

public import Cyc22PaleyBandSixSkewRigid
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Skew

theorem reflected_site {z d : F} {i : Fin 5} (h : z+d ∈ fourWings z i) :
    z+(-d) ∈ fourWings z i := by
  simp only [fourWings,Finset.mem_insert,Finset.mem_singleton,sub_eq_add_neg] at h ⊢
  rcases h with e|e
  · exact .inr (by rw [add_left_cancel e])
  · exact .inl (by rw [add_left_cancel e,neg_neg])

theorem missing (z : F) (r : Fin 10) : z+(-(step r)) ∉ arcs z (step r) crest := by
  intro h
  rw [arcs] at h
  obtain ⟨x,hx,e⟩ := Finset.mem_image.mp h
  have he : x = -1 := by
    apply mul_right_cancel₀ (step_ne r)
    rw [neg_one_mul]
    exact add_left_cancel e
  exact (show (-1:F) ∉ crest by decide) (he ▸ hx)

theorem separate (u : Tilt) (v : Crown) : tilted u ≠ crown v := by
  obtain ⟨z,r,b⟩ := u
  obtain ⟨w,c,t⟩ := v
  intro h
  simp only [tilted,crown] at h
  obtain ⟨he,hw,_⟩ := facing_eq
    (by rw [crest_size,Finset.card_singleton]; decide)
    (by rw [crowns_count w t.property.ne,Finset.card_singleton]; decide) h
  have hz := Finset.singleton_inj.mp hw
  subst w
  have hx := arc_mem z (step r) (S := crest) (t := 1) (by decide)
  rw [one_mul,he,Finset.mem_insert] at hx
  apply missing z r
  rw [he]
  apply Finset.mem_insert.mpr
  apply Or.inr
  rcases hx with e|hm
  · exact (step_ne r (add_left_cancel (e.trans (add_zero z).symm))).elim
  · rw [arms,Finset.mem_union] at hm ⊢
    exact hm.imp reflected_site reflected_site

theorem paired_data (v : ColLabel) :
    (paired v).card = 6 ∧ majority (paired v) = 4 ∧ doubles (paired v) = 0 := by
  obtain ⟨k,i,c⟩ := v
  let d := fourRay i
  have h : (arcs k d poles ∩ shorter k d).card = 0 := by
    apply Finset.card_eq_zero.mpr
    ext x
    constructor
    · intro hx
      obtain ⟨hp,hn⟩ := Finset.mem_inter.mp hx
      rw [arcs] at hp
      rw [← small_read,arcs] at hn
      obtain ⟨p,pp,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨n,nn,e⟩ := Finset.mem_image.mp hn
      have he : n = p := affine_inj k (four_ray_ne i) e
      have hf : Disjoint poles normD := by decide
      exact (Finset.disjoint_left.mp hf pp (he ▸ nn)).elim
    · simp
  have hs := facing_stats (arcs k (fourRay i) poles) (shorter k (fourRay i)) c
  rw [poles_size,short_size,h] at hs
  exact hs

end Skew

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
