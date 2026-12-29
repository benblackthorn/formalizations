module

public import Cyc22PaleyBandSixInjective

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

theorem crown_data (u : Crown) : (crown u).card = 6 ∧ majority (crown u) = 5 := by
  obtain ⟨z,b,t⟩ := u
  have h := facing_stats (insert z (arms z t.val.1 t.val.2)) {z} b
  rw [crowns_count z t.property.ne,Finset.card_singleton] at h
  exact ⟨h.1,h.2.1⟩

theorem brace_data (u : Brace) : (brace u).card = 6 ∧ majority (brace u) = 4 := by
  obtain ⟨z,b,t,l⟩ := u
  have h := facing_stats (arms z t.val.1 t.val.2) (fourWings z l) b
  rw [arms_count z t.property.ne,four_wings_size] at h
  exact ⟨h.1,h.2.1⟩

theorem shelf_data (u : Shelf) :
    (shelf u).card = 6 ∧ majority (shelf u) = 4 ∧ doubles (shelf u) = 0 := by
  obtain ⟨z,b,⟨t,l⟩⟩ := u
  have h := facing_stats (arms z t.val.1 t.val.2) (fourWings z l.val) b
  rw [arms_count z t.property.ne,four_wings_size,arms_off z l.property.1 l.property.2] at h
  exact h

theorem heart_data (u : Heart) :
    (heart u).card = 6 ∧ majority (heart u) = 3 ∧ doubles (heart u) = 1 := by
  obtain ⟨z,t⟩ := u
  have h := facing_stats (fourTriple z t.val.1) (fourTriple z t.val.2) false
  rw [four_triple_size,four_triple_size,triples_meet z t.property] at h
  exact h

theorem crown_positive (q : C22ProjectiveRoot) (u : Crown) (v : Shelf) :
    (crown u,shelf v) ∈ live q := by
  obtain ⟨hu,ha⟩ := crown_data u
  obtain ⟨hv,hc,hd⟩ := shelf_data v
  refine Finset.mem_filter.mpr ⟨mem_shape.mpr ⟨hu,hv⟩,?_,?_⟩
  · change doubles (shelf v) < bandMinority (crown u) ∧
      bandMinority (crown u) < bandMinority (shelf v)
    have h := (split_numbers (crown u)).1
    have g := (split_numbers (shelf v)).1
    omega
  · obtain ⟨z,b,t⟩ := u
    obtain ⟨k,c,⟨s,l⟩⟩ := v
    obtain ⟨_,_,w⟩ := even_channels q z k t.property.ne s.val.1 s.val.2 l.val
    exact signed_positive w b c

theorem brace_positive (q : C22ProjectiveRoot) (u : Brace) (v : Heart) :
    (brace u,heart v) ∈ live q := by
  obtain ⟨hu,ha⟩ := brace_data u
  obtain ⟨hv,hc,hd⟩ := heart_data v
  refine Finset.mem_filter.mpr ⟨mem_shape.mpr ⟨hu,hv⟩,?_,?_⟩
  · change doubles (heart v) < bandMinority (brace u) ∧
      bandMinority (brace u) < bandMinority (heart v)
    have h := (split_numbers (brace u)).1
    have g := (split_numbers (heart v)).1
    omega
  · obtain ⟨z,b,t,l⟩ := u
    obtain ⟨k,s⟩ := v
    obtain ⟨_,_,w⟩ := odd_channels q z k t.property.ne l s.val.1 s.val.2
    exact signed_positive w b false

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
