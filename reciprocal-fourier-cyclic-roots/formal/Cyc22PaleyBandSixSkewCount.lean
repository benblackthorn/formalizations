module

public import Cyc22PaleyBandSixSkewDistinct
public import Cyc22PaleyBandSixReflectionCost
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod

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

/-- Product of tilted row masks and paired column masks. -/
@[expose] def family : Finset Masks :=
  (Finset.univ.image tilted) ×ˢ (Finset.univ.image paired)

attribute [local irreducible] family evenPairs oddPairs

theorem size : family.card = 24200 := by
  rw [family,Finset.card_product,Finset.card_image_of_injective _ tilted_inj,
    Finset.card_image_of_injective _ paired_inj,Finset.card_univ,Finset.card_univ]
  simp only [Tilt,ColLabel,Fintype.card_prod,ZMod.card,Fintype.card_fin,
    Fintype.card_bool]

theorem tilt_data (u : Tilt) :
    (tilted u).card = 6 ∧ majority (tilted u) = 5 := by
  obtain ⟨z,r,b⟩ := u
  have h := facing_stats (arcs z (step r) crest) {z} b
  rw [crest_size,Finset.card_singleton] at h
  exact ⟨h.1,h.2.1⟩

theorem member (q : C22ProjectiveRoot) : family ⊆ live q := by
  rintro ⟨U,V⟩ h
  rw [family,Finset.mem_product,Finset.mem_image,Finset.mem_image] at h
  obtain ⟨⟨u,_,rfl⟩,v,_,rfl⟩ := h
  obtain ⟨hu,ha⟩ := tilt_data u
  obtain ⟨hv,hc,hd⟩ := paired_data v
  refine Finset.mem_filter.mpr ⟨mem_shape.mpr ⟨hu,hv⟩,?_,?_⟩
  · change doubles (paired v) < bandMinority (tilted u) ∧
      bandMinority (tilted u) < bandMinority (paired v)
    have h := (split_numbers (tilted u)).1
    have g := (split_numbers (paired v)).1
    omega
  · obtain ⟨z,r,b⟩ := u
    obtain ⟨k,i,c⟩ := v
    exact signed_positive (skew_channels q z k (step_ne r) (fourRay i)) b c

theorem new_labels : Disjoint family accounted := by
  apply Finset.disjoint_left.mpr
  rintro ⟨U,V⟩ hp hg
  rw [family,Finset.mem_product,Finset.mem_image,Finset.mem_image] at hp
  obtain ⟨⟨u,_,rfl⟩,v,_,rfl⟩ := hp
  have h := (paired_data v).2.1
  rw [accounted,Finset.mem_union,Finset.mem_union] at hg
  rcases hg with hc|he|ho
  · have hm := (child_gate hc).2.2.1
    omega
  · rw [evenPairs,Finset.mem_product,Finset.mem_image] at he
    obtain ⟨⟨x,_,hx⟩,_⟩ := he
    exact separate u x hx.symm
  · have hm := (odd_shape ho).1
    omega

/-- Outside masks remaining after the skew family is removed. -/
@[expose] def afterSkew (q : C22ProjectiveRoot) := outside q \ family

theorem contribution (q : C22ProjectiveRoot) :
    bandTotal 6 = 992200 + 2 * ((afterSkew q).card : ℤ) := by
  have h : family ⊆ outside q := by
    intro p hp
    exact Finset.mem_sdiff.mpr ⟨member q hp,Finset.disjoint_left.mp new_labels hp⟩
  have hc := Finset.card_sdiff_add_card_eq_card h
  rw [size] at hc
  rw [reflected q,afterSkew]
  omega

end Skew

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
