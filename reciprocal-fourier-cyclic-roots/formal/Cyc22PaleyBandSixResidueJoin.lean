module

public import Cyc22PaleyBandSixResidueCode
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

namespace Residues

/-- Products of the residue row and column images. -/
@[expose] def family : Finset Masks :=
  (Finset.univ.image row) ×ˢ (Finset.univ.image col)

attribute [local irreducible] family Skew.family evenPairs oddPairs

theorem size : family.card = 9680 := by
  rw [family,Finset.card_product,Finset.card_image_of_injective _ row_inj,
    Finset.card_image_of_injective _ col_inj,Finset.card_univ,Finset.card_univ]
  simp only [Pool,Rays,Fintype.card_prod,ZMod.card,Fintype.card_fin,
    Fintype.card_bool]

theorem centred (X : Keys) (z : F) (hz : z ∈ X) (b : Bool) :
    doubles (facing X {z} b) = 1 := by
  have he : X ∩ {z} = ({z} : Keys) :=
    Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hz)
  rw [(facing_stats X {z} b).2.2,he,Finset.card_singleton]

theorem crown_double (r : Crown) : doubles (crown r) = 1 := by
  obtain ⟨z,b,t⟩ := r
  exact centred (insert z (arms z t.val.1 t.val.2)) z (Finset.mem_insert_self _ _) b

theorem tilt_double (r : Skew.Tilt) : doubles (Skew.tilted r) = 1 := by
  obtain ⟨z,i,b⟩ := r
  refine centred (arcs z (step i) Skew.crest) z ?_ b
  simpa only [zero_mul,add_zero] using
    arc_mem z (step i) (S := Skew.crest) (t := 0) (by decide)

theorem residue_positive (q : C22ProjectiveRoot) (u : Pool) (v : Rays) :
    (row u,col v) ∈ live q := by
  obtain ⟨hu,ha,_⟩ := row_data u
  obtain ⟨hv,hc,hd⟩ := col_data v
  refine Finset.mem_filter.mpr ⟨mem_shape.mpr ⟨hu,hv⟩,?_,?_⟩
  · change doubles (col v) < bandMinority (row u) ∧
      bandMinority (row u) < bandMinority (col v)
    have h := (split_numbers (row u)).1
    have g := (split_numbers (col v)).1
    omega
  · obtain ⟨z,t,b⟩ := u
    obtain ⟨k,i,s,c⟩ := v
    exact signed_positive
      (residue_channels q z k (direction t) (fourRay i) s (direction_ne t) (four_ray_ne i))
      b c

theorem fresh (q : C22ProjectiveRoot) : family ⊆ Skew.afterSkew q := by
  rintro ⟨U,V⟩ hp
  rw [family,Finset.mem_product,Finset.mem_image,Finset.mem_image] at hp
  obtain ⟨⟨u,_,rfl⟩,v,_,rfl⟩ := hp
  have a := (row_data u).2.2
  have b := (col_data v).2.1
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨residue_positive q u v,?_⟩,?_⟩
  · intro h
    rw [accounted,Finset.mem_union,Finset.mem_union] at h
    rcases h with hc|he|ho
    · have h := (child_gate hc).2.2.1
      omega
    · rw [evenPairs,Finset.mem_product,Finset.mem_image] at he
      obtain ⟨⟨r,_,hr⟩,_⟩ := he
      have h := crown_double r
      rw [hr] at h
      exact Nat.zero_ne_one (a.symm.trans h)
    · have h := (odd_shape ho).1
      omega
  · intro h
    rw [Skew.family,Finset.mem_product,Finset.mem_image] at h
    obtain ⟨⟨r,_,hr⟩,_⟩ := h
    have he := tilt_double r
    rw [hr] at he
    exact Nat.zero_ne_one (a.symm.trans he)

end Residues

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
