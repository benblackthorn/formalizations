module

public import Cyc22PaleyFourOriented
public import Cyc22LiteralResidualTransposeRank
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {U V : Shore}

theorem four_flip_sites (h : (U,V) ∈ positiveSites q 4 4) :
    (V,U) ∈ positiveSites q 4 4 := by
  obtain ⟨hs,hf,hl⟩ := Finset.mem_filter.mp h
  obtain ⟨hu,hv⟩ := mem_shape.mp hs
  change U.card = 4 at hu
  change V.card = 4 at hv
  refine Finset.mem_filter.mpr ⟨mem_shape.mpr ⟨hv,hu⟩,?_,?_⟩
  · change majority V + doubles U ≤ U.card ∧ doubles V + majority U ≤ U.card
    change majority U + doubles V ≤ V.card ∧ doubles U + majority V ≤ V.card at hf
    omega
  · simp only [loss_sites] at hl ⊢
    rw [c22OrderedFourierMinor_rank_swap q U V,hv,← hu]
    exact hl

/-- Strictly different majority sizes distinguish the two orientations.
Both terms concern original ordered masks at one primitive q. -/
theorem four_exhaust (h : (U,V) ∈ positiveSites q 4 4) :
    (U ∈ fourRows ∧ V ∈ fourCols) ∨ (V ∈ fourRows ∧ U ∈ fourCols) := by
  obtain ⟨hs,hf,hl⟩ := Finset.mem_filter.mp h
  obtain ⟨hu,hv⟩ := mem_shape.mp hs
  change U.card = 4 at hu
  change V.card = 4 at hv
  obtain ⟨ha,hb,_⟩ := split_numbers U
  obtain ⟨hd,he,_⟩ := split_numbers V
  obtain ⟨ht,h₁,h₂⟩ := positive_bounds (q := q) (U := U) (V := V) (by omega) hf hl
  simp only [loss_sites] at hl
  change 0 < (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ) at hl
  by_cases hm : majority U = 3
  · exact .inl (four_oriented (q := q) hu hv hm (by omega) (by omega) (by omega))
  · have hr : (c22OrderedFourierMinor q V U).rank < V.card := by
      rw [c22OrderedFourierMinor_rank_swap q U V]
      omega
    exact .inr (four_oriented hv hu (by omega) (by omega) (by omega) hr)

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
