module

public import Cyc22PaleyNoGeometric
public import Cyc22PaleyTwoPowerColour

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- The last minor is needed only in the nonzero-first-moment case. -/
structure PowerLadder (P N : Keys) : Prop where
  third : wordPower P N 1 * wordPower P N 3 = wordPower P N 2 * wordPower P N 2
  fourth : wordPower P N 1 * wordPower P N 4 = wordPower P N 2 * wordPower P N 3
  fifth : wordPower P N 1 ≠ 0 →
    wordPower P N 1 * wordPower P N 5 = wordPower P N 2 * wordPower P N 4

variable {P N : Keys}

theorem ladder_zero (a : OneHole P N 0) (h : PowerLadder P N) :
    wordPower P N 1 = 0 ∧ wordPower P N 2 = 0 := by
  have h₁ : wordPower P N 1 = 0 := by
    by_contra hn
    let c := wordPower P N 2 / wordPower P N 1
    have hc : wordPower P N 1 * c = wordPower P N 2 := by
      dsimp only [c]
      rw [mul_comm,div_mul_cancel₀ _ hn]
    apply no_signed_geometric (c := c) a
    intro k hk
    apply mul_left_cancel₀ hn
    rw [← mul_assoc,hc]
    have hs : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hs with rfl|rfl|rfl|rfl
    · exact mul_comm _ _
    · exact h.third
    · exact h.fourth
    · exact h.fifth hn
  have hv := h.third
  rw [h₁,zero_mul] at hv
  exact ⟨h₁,(mul_eq_zero.mp hv.symm).elim id id⟩

theorem ladder_colour (a : OneHole P N 0) (h : PowerLadder P N) :
    ∃ c, P = colour c ∧ N = colour (!c) := by
  obtain ⟨h₁,h₂⟩ := ladder_zero a h
  have hs : (1 : F) ∈ P ∪ N := by
    rw [a.all_but]
    exact Finset.mem_erase.mpr ⟨one_ne_zero,Finset.mem_univ _⟩
  rcases Finset.mem_union.mp hs with hp|hn
  · obtain ⟨hv,hw⟩ := zero_powers_read a h₁ h₂
    have e := powers_at_one a.even a.zero_site hp hv hw
    have t := a.other_colour (c := false) (by simpa [recentre] using e)
    exact ⟨false,e,by simpa [recentre] using t⟩
  · have hv : wordPower N P 1 = 0 := by rw [wordPower_flip,h₁,neg_zero]
    have hw : wordPower N P 2 = 0 := by rw [wordPower_flip,h₂,neg_zero]
    obtain ⟨hv',hw'⟩ := zero_powers_read a.exchange hv hw
    have e := powers_at_one a.odd a.exchange.zero_site hn hv' hw'
    have t := a.exchange.other_colour (c := false) (by simpa [recentre] using e)
    exact ⟨true,by simpa [recentre] using t,e⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
