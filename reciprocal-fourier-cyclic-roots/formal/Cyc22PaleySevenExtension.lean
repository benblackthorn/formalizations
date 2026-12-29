module

public import Cyc22PaleySevenSupport
import Mathlib.Data.Finset.Card
public import Cyc22PaleyNineComplete

import Mathlib.Data.Finset.Insert

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField

variable {q : C22ProjectiveRoot} {U V : Shore}

theorem insert_fits (hf : Fits (U,V)) (i : Fin 22) : Fits (U,insert i V) := by
  have hs : V ⊆ insert i V := Finset.subset_insert _ _
  have hj := (doubles_bounds hs).2
  have hk := (majority_bounds hs).2
  change majority U + doubles V ≤ V.card ∧ doubles U + majority V ≤ V.card at hf
  change majority U + doubles (insert i V) ≤ (insert i V).card ∧
    doubles U + majority (insert i V) ≤ (insert i V).card
  omega

/-- The sign word is recovered at the same q. An extension comes
from a parent, rather than merely having its predicted mass. -/
theorem extends_iff (p : (U,V) ∈ positiveSites q 7 8) (i : Fin 22) (hi : i ∉ V) :
    0 < loss q (sites (U,insert i V)) ↔
      ∃ W, V ⊆ W ∧ i ∈ W ∧ (U,W) ∈ positiveSites q 7 10 := by
  constructor
  · intro hl
    obtain ⟨hs,hf,_⟩ := Finset.mem_filter.mp p
    obtain ⟨hu,hv⟩ : U.card = 7 ∧ V.card = 8 := mem_shape.mp hs
    have hw : (U,insert i V) ∈ positiveSites q 7 9 := by
      refine Finset.mem_filter.mpr ⟨mem_shape.mpr ⟨hu,?_⟩,insert_fits hf i,hl⟩
      change (insert i V).card = 9
      rw [Finset.card_insert_of_notMem hi,hv]
    obtain ⟨W,hW,hp⟩ := actual_parent hw
    exact ⟨W,(Finset.subset_insert i V).trans hW,hW (Finset.mem_insert_self i V),hp⟩
  · rintro ⟨W,hW,hw,hp⟩
    exact extend_positive q (Finset.Subset.refl U) (Finset.insert_subset hw hW)
      (Finset.mem_filter.mp hp).2.2

end SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
