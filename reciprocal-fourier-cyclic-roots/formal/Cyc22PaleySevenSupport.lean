module

public import Cyc22PaleySevenParent
public import Cyc22PaleySixEight
public import Cyc22SquareSortedRank
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase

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

theorem shadow_sub (q : C22ProjectiveRoot) :
    twoShadow ⊆ positiveSites q 7 8 := by
  rintro ⟨U,V⟩ hp
  obtain ⟨hv,W,hw,ha⟩ := (mem_twoShadow q).mp hp
  obtain ⟨hu,h₁,h₂,h₀,h₃,h₄⟩ := parent_stats ha
  have hj := (doubles_bounds hw).1
  have hk := (majority_bounds hw).1
  have hl := (Finset.mem_filter.mp ha).2.2
  refine Finset.mem_filter.mpr ⟨mem_shape.mpr ⟨hu,hv⟩,?_,
    extend_positive q (Finset.Subset.refl U) hw hl⟩
  change majority U + doubles V ≤ V.card ∧ doubles U + majority V ≤ V.card
  omega

theorem erase_rank (p : (U,V) ∈ positiveSites q 7 8) (i : Fin 22) (hi : i ∈ U) :
    (c22OrderedFourierMinor q (U.erase i) V).rank = 6 := by
  obtain ⟨hs,hf,_⟩ := Finset.mem_filter.mp p
  obtain ⟨hu,hv⟩ : U.card = 7 ∧ V.card = 8 := mem_shape.mp hs
  apply six_eight_rank q (by rw [Finset.card_erase_of_mem hi,hu]) hv
  have hj := (doubles_bounds (Finset.erase_subset i U)).1
  have hk := (majority_bounds (Finset.erase_subset i U)).1
  change majority U + doubles V ≤ V.card ∧ doubles U + majority V ≤ V.card at hf
  change majority (U.erase i) + doubles V ≤ V.card ∧
    doubles (U.erase i) + majority V ≤ V.card
  omega

theorem ordered_rank (p : (U,V) ∈ positiveSites q 7 8) :
    (c22OrderedFourierMinor q U V).rank = 6 := by
  obtain ⟨hs,_,hl⟩ := Finset.mem_filter.mp p
  have hu : U.card = 7 := (mem_shape.mp hs).1
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
  have he := submask_rank q (Finset.erase_subset i U) (Finset.Subset.refl V)
  rw [erase_rank p i hi] at he
  simp only [loss_sites] at hl
  change 0 < (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ) at hl
  omega

end SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
