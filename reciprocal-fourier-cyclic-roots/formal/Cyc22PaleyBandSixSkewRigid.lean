module

public import Cyc22PaleyBandSixSkewMasks
import Mathlib.Data.Finset.Image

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

theorem product_unit {a b : F} (ha : a ∈ crest) (hb : b ∈ crest) (e : a*b = 1) :
    a = 1 := by
  simp only [crest,Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl|rfl
  all_goals first | rfl | (exfalso; revert e; decide)

theorem arc_recover (z : F) {r s : Fin 10}
    (h : arcs z (step r) crest = arcs z (step s) crest) : r = s := by
  have hr := arc_mem z (step r) (S := crest) (t := 1) (by decide)
  have hs := arc_mem z (step s) (S := crest) (t := 1) (by decide)
  rw [one_mul,h,arcs] at hr
  rw [one_mul,← h,arcs] at hs
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hr
  obtain ⟨b,hb,hf⟩ := Finset.mem_image.mp hs
  have h₁ := add_left_cancel he
  have h₂ := add_left_cancel hf
  have hu : a*b = 1 := by
    apply mul_right_cancel₀ (step_ne r)
    rw [mul_assoc,h₂,h₁,one_mul]
  rw [product_unit ha hb hu,one_mul] at h₁
  exact step_inj _ _ h₁.symm

theorem tilted_inj : Function.Injective tilted := by
  rintro ⟨z,r,b⟩ ⟨w,s,c⟩ h
  simp only [tilted] at h
  obtain ⟨he,hw,rfl⟩ := facing_eq
    (by rw [crest_size,Finset.card_singleton]; decide)
    (by rw [crest_size,Finset.card_singleton]; decide) h
  have hz := Finset.singleton_inj.mp hw
  subst w
  rw [arc_recover z he]

theorem paired_inj : Function.Injective paired := by
  rintro ⟨z,i,b⟩ ⟨w,j,c⟩ h
  simp only [paired] at h
  obtain ⟨_,hw,rfl⟩ := facing_eq
    (by rw [poles_size,short_size]; decide)
    (by rw [poles_size,short_size]; decide) h
  obtain ⟨rfl,rfl⟩ := four_wings_unique (z := z) (w := w) (i := i) (j := j) hw
  rfl

end Skew

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
