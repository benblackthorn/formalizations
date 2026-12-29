module

public import Cyc22PaleyFiveOrient
public import Cyc22SquareLossBudget
public import Cyc22LiteralResidualTransposeRank

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem five_rank (q : C22ProjectiveRoot) {U V : Shore}
    (hu : U.card = 5) (hv : V.card = 5 ∨ V.card = 6) (hf : Fits (U,V)) :
    (c22OrderedFourierMinor q U V).rank = 5 := by
  have hz := loss_nonneg q (sites (U,V))
  simp only [loss_sites] at hz
  change 0 ≤ (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ) at hz
  by_contra hn
  have hr : (c22OrderedFourierMinor q U V).rank < U.card := by omega
  have hl : 0 < loss q (sites (U,V)) := by
    rw [loss_sites]
    change 0 < (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ)
    omega
  obtain ⟨hs,he,ht⟩ := positive_bounds (q := q) (U := U) (V := V) (by omega) hf hl
  obtain ⟨ha,hb,_⟩ := split_numbers U
  obtain ⟨hd,hk,_⟩ := split_numbers V
  by_cases hm : majority U = 4
  · exact five_oriented (q := q) (V := V) hu (by omega) hm (by omega) (by omega) hr
  · have hv₅ : V.card = 5 := by omega
    have hr' : (c22OrderedFourierMinor q V U).rank < V.card := by
      rw [c22OrderedFourierMinor_rank_swap q U V]
      omega
    exact five_oriented (q := q) (V := U) hv₅ hu.symm.le (by omega) (by omega) (by omega) hr'

theorem five_empty (q : C22ProjectiveRoot) {n : ℕ} (hn : n = 5 ∨ n = 6) :
    positiveSites q 5 n = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨U,V⟩ hp
  obtain ⟨hs,hf,hl⟩ := Finset.mem_filter.mp hp
  obtain ⟨hu,hv⟩ := mem_shape.mp hs
  dsimp only at hu hv
  have hr := five_rank q (U := U) (V := V) hu (by omega) hf
  rw [loss_sites,hu] at hl
  change 0 < (5 : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ) at hl
  omega

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
