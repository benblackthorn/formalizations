module

public import Cyc22PaleyThreeChoices
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

open Legendre.Kary.Signed.C22PrimeNewton (atValue atValue_X zero_of_two_values)

/-- Avoiding the two bad factors may require different triples. -/
theorem forced_three {P N T : Keys} (h : OrderMoments P N T) (hc : T.card = 5) :
    shiftedMoment P N 2 = 0 ∧ shiftedMoment P N 3 = 0 ∧ shiftedMoment P N 4 = 0 := by
  obtain ⟨t,ht,u,hu,E,he,hv⟩ := three_left hc
  obtain ⟨v,h₁,h₂⟩ := linear_choice t u he
  obtain ⟨w,h₃,h₄⟩ := quadratic_choice t u he
  have hf := three_forces h ht hu (hv v h₁).1 (hv v h₁).2
  have hg := four_forces h ht hu (hv v h₁).1 (hv v h₁).2 h₂
  exact ⟨hf,hg,five_forces h ht hu (hv w h₃).1 (hv w h₃).2 h₄ hf hg⟩

/-- The nine residues modulo eleven other than zero and one. -/
@[expose] def interiorNine : Keys := (Finset.univ.erase 0).erase 1

/-- Partition of the nine interior residues into sets of sizes five and four. -/
structure SplitNine (P N : Keys) : Prop where
  big : P.card = 5
  small : N.card = 4
  apart : Disjoint P N
  covers : P ∪ N = interiorNine

/-- These three small identities only range over the nine nonhole
sites. Neither P nor N is enumerated. -/
theorem all_moments :
    (∑ i ∈ interiorNine, (i^2-i)) = 0 ∧
    (∑ i ∈ interiorNine, (i^3-i)) = 0 ∧
    (∑ i ∈ interiorNine, (i^4-i)) = 0 := by
  decide

theorem unsigned_of_shift {P N : Keys} (b : SplitNine P N) (k : ℕ)
    (hz : (∑ i ∈ interiorNine, (i^k-i)) = 0) (he : shiftedMoment P N k = 0) :
    (∑ i ∈ N, i^k) = ∑ i ∈ N, i := by
  rw [← b.covers,Finset.sum_union b.apart] at hz
  unfold shiftedMoment signSum at he
  rw [sub_eq_zero] at he
  rw [he,← two_mul] at hz
  exact sub_eq_zero.mp (by
    rw [← Finset.sum_sub_distrib]
    exact (mul_eq_zero.mp hz).resolve_left (by decide : (2 : F) ≠ 0))

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
