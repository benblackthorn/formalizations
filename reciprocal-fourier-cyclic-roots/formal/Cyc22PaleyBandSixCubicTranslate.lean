module

public import Cyc22PaleyBandSixCubicCentres
public import Cyc22PaleyBandSixResidueMasks
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset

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

namespace Cubic

/-- All three-element subsets of the residue field. -/
@[expose] def allTriples : Finset Keys := (Finset.univ : Keys).powersetCard 3

/-- Triples selected by their prescribed mean. -/
@[expose] def level (k : F) := allTriples.filter (tripleAt k)

theorem level_mem {S : Keys} {k : F} : S ∈ level k ↔ tripleAt k S := by
  rw [level,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,h.1⟩,h⟩⟩

theorem centre_unique {S : Keys} {k l : F} (hk : tripleAt k S) (hl : tripleAt l S) :
    k = l :=
  mul_left_cancel₀ (show (3:F) ≠ 0 by decide) (hk.2.symm.trans hl.2)

theorem shift {S : Keys} {k : F} (h : tripleAt k S) (l : F) :
    tripleAt (l+k) (arcs l 1 S) := by
  refine ⟨?_,?_⟩
  · rw [arc_card l one_ne_zero]
    exact h.1
  rw [arcs,Finset.sum_image (affine_inj l one_ne_zero).injOn]
  simp only [mul_one]
  change (∑ x ∈ S, (l + x)) = 3 * (l + k)
  rw [Finset.sum_add_distrib,Finset.sum_const,h.1,h.2,nsmul_eq_mul]
  ring

theorem unshift (S : Keys) (k : F) : arcs k 1 (arcs (-k) 1 S) = S := by
  unfold arcs
  have he : (fun x : F => k+x*1) ∘ (fun x : F => -k+x*1) = id := by
    funext x
    simp only [Function.comp_apply,id_eq]
    ring
  rw [Finset.image_image,he,Finset.image_id]

theorem level_size (k : F) : (level k).card = (level 0).card := by
  have hs : level k = (level 0).image (arcs k 1) := by
    ext S
    rw [level_mem,Finset.mem_image]
    constructor
    · intro h
      refine ⟨arcs (-k) 1 S,level_mem.mpr ?_,unshift S k⟩
      simpa only [neg_add_cancel] using shift h (-k)
    · rintro ⟨T,ht,rfl⟩
      simpa only [add_zero] using shift (level_mem.mp ht) k
  rw [hs,Finset.card_image_of_injective _ (Residues.arc_inj k one_ne_zero)]

end Cubic

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
