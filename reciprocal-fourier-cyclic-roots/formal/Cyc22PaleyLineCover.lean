module

public import Cyc22PaleyIntegerLine
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

variable {a b c : ℂ} {T : Keys}

theorem two_types (ha : a ≠ 0) (hb : b ≠ 0) (ht : T.card = 5)
    (h : ∀ z ∈ T, OnDigitLine a b c z) :
    ∃ u ∈ digitTypes, ∃ v ∈ digitTypes, OnDigitLine a b c u ∧
      OnDigitLine a b c v ∧ signedDigit u ≠ signedDigit v := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  have hs : ∃ y ∈ T, signedDigit x ≠ signedDigit y := by
    by_contra hn
    have hf : T ⊆ digitFibre x := by
      intro z hz
      have he : signedDigit z = signedDigit x := by
        by_contra h'
        exact hn ⟨z,hz,Ne.symm h'⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,
        (equal_coordinates ha hb (h z hz) (h x hx)).mp he⟩
    have hl := (Finset.card_le_card hf).trans (digit_fibre_bound x)
    omega
  obtain ⟨y,hy,hn⟩ := hs
  obtain ⟨u,hu,hu'⟩ := digit_type x
  obtain ⟨v,hv,hv'⟩ := digit_type y
  refine ⟨u,hu,v,hv,on_type (h x hx) hu',on_type (h y hy) hv',?_⟩
  rw [← (Finset.mem_filter.mp hu').2.1,← (Finset.mem_filter.mp hv').2.1]
  exact hn

theorem omitted_line (ha : a ≠ 0) (hb : b ≠ 0) (ht : T.card = 5)
    (h : ∀ z ∈ T, OnDigitLine a b c z) : T = oppositeXᶜ := by
  obtain ⟨u,hu,v,hv,h₁,h₂,hn⟩ := two_types ha hb ht h
  have hm := mt (equal_coordinates ha hb h₁ h₂).mpr hn
  have hs : T ⊆ lineSites u v := fun z hz =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,line_integer_zero ha h₁ h₂ (h z hz)⟩
  have he := oblique_line u hu v hv hn hm
    (show 5 ≤ (lineSites u v).card by rw [← ht]; exact Finset.card_le_card hs)
  rw [he] at hs
  exact Finset.eq_of_subset_of_card_le hs (by rw [ht]; decide)

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
