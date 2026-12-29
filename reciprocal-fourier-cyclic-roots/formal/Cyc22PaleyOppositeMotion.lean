module

public import Cyc22PaleyOppositeRows
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

theorem moved_majority (g : C22OrbitMotion) (p : ZMod 2) (U : Shore) :
    majority (c22OrbitMove g p U) = majority U := by
  have he := (split_numbers (c22OrbitMove g p U)).1
  have hf := (split_numbers U).1
  rw [minority_move,c22OrbitMove_card] at he
  omega

/-- Motion on the columns and rows is independent. The rank theorem
restores the same q after the two affine transports. -/
theorem full_positive_image {q : C22ProjectiveRoot} {m n : ℕ} {A B U V : Shore}
    (hp : (A,B) ∈ positiveSites q m n) (hu : U ∈ fullCell A) (hv : V ∈ fullCell B) :
    (U,V) ∈ positiveSites q m n := by
  obtain ⟨g,s,rfl⟩ := full_move hu
  obtain ⟨t,p,rfl⟩ := full_move hv
  obtain ⟨he,hf,hl⟩ := Finset.mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_shape.mp he
  refine Finset.mem_filter.mpr ⟨mem_shape.mpr ⟨(c22OrbitMove_card g s A).trans ha,
    (c22OrbitMove_card t p B).trans hb⟩,?_,?_⟩
  · simpa only [Fits,moved_majority,doubles_move,c22OrbitMove_card] using hf
  · simpa only [loss_sites,c22OrbitMove_card,c22OrderedFourierMinor_rank_move] using hl

theorem move_submask (g : C22OrbitMotion) (s : ZMod 2) {W U : Shore} (h : W ⊆ U) :
    c22OrbitMove g s W ⊆ c22OrbitMove g s U :=
  Finset.map_subset_map.mpr h

theorem move_old_row (g : C22OrbitMotion) (s : ZMod 2) (r : RowParam) :
    ∃ t, rowCode t = c22OrbitMove g s (rowCode r) := by
  have h : c22OrbitMove g s (rowCode r) ∈ fullCell (rowCode r) :=
    full_mem.mpr ⟨s,(c22OrbitLayer_mem _ _ _).mpr ⟨g,rfl⟩⟩
  rw [row_cell] at h
  obtain ⟨t,_,e⟩ := Finset.mem_image.mp h
  exact ⟨t,e⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
