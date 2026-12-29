module

public import Cyc22PaleyBandSixCubicTranslate
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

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

theorem levels_apart :
    (↑(Finset.univ : Keys) : Set F).PairwiseDisjoint level := by
  intro k _ l _ h
  apply Finset.disjoint_left.mpr
  intro S hk hl
  exact h (centre_unique (level_mem.mp hk) (level_mem.mp hl))

theorem all_levels : allTriples = Finset.univ.biUnion level := by
  ext S
  rw [Finset.mem_biUnion]
  constructor
  · intro hs
    have he := (Finset.mem_powersetCard.mp hs).2
    let t := ∑ v ∈ S, v
    refine ⟨4*t,Finset.mem_univ _,level_mem.mpr ⟨he,?_⟩⟩
    change t = 3*(4*t)
    rw [← mul_assoc,show (3:F)*4 = 1 by decide,one_mul]
  · rintro ⟨k,_,hk⟩
    exact (Finset.mem_filter.mp hk).1

theorem fifteen (k : F) : (level k).card = 15 := by
  have h : allTriples.card = 165 := by
    rw [allTriples,Finset.card_powersetCard,Finset.card_univ,ZMod.card]; decide
  rw [all_levels,Finset.card_biUnion levels_apart] at h
  have e : (∑ j : F, (level j).card) = ∑ _j : F, (level 0).card :=
    Finset.sum_congr rfl (fun j _ => level_size j)
  rw [e,Finset.sum_const,Finset.card_univ,ZMod.card,smul_eq_mul] at h
  rw [level_size k]
  omega

end Cubic

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
