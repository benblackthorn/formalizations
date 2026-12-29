module

public import Cyc22PaleyBandEightFifthOverlap

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

open Polynomial IntegralJet

variable {p : BandSeven.Parity.Panel} {h n : Three} {u : IntegralDual p.points}
  {b : F[X]} {v : ↥h.sites → F[X]}

theorem center_weight (P : Inlet u h.sites n.sites b v) (hs : h.total = 0)
    (hd : Disjoint h.sites n.sites) (hz : p.total = 0) (hq : qa p ≠ 0) :
    ((qa p)^2-qc p)*(n.total^3+h.second*n.total) = (qa p)^2*h.product := by
  have h₀ := zeroth P hs
  have h₂ := center_second P hs hz hq
  have h₁ : flux h n 1 ≠ 0 := fun t => vandermonde hs hd h₀ t h₂
  have he := center_fourth P hs hz h₂
  rw [fourth_response h₀ h₂] at he
  apply mul_right_cancel₀ h₁
  have char11 : (11 : F) = 0 := by decide
  linear_combination ((qa p)^2-qc p)*flux h n 1*pulse_sum h₀ - 3*he +
    (qa p)^2*h.product*flux h n 1*char11

/-- Admissible field ratios nine, five and seven. -/
abbrev Ratio (r : F) : Prop := r = 9 ∨ r = 5 ∨ r = 7

theorem center_numerics (P : Inlet u h.sites n.sites b v) (hs : h.total = 0)
    (hd : Disjoint h.sites n.sites) (hz : p.total = 0) (hn : 0 ∉ p.points) :
    h.product ≠ 0 ∧ ∃ r : F, Ratio r ∧ qc p = r*(qa p)^2 ∧
      (1-r)*(n.total^3+h.second*n.total) = h.product := by
  have hq := (qlive hn hz).2
  have he := center_weight P hs hd hz hq
  have hr : ∃ r : F, Ratio r ∧ qc p = r*(qa p)^2 := by
    rcases ratio_either hn hz with h|h|h
    · exact ⟨9,.inl rfl,h⟩
    · exact ⟨5,.inr (.inl rfl),h⟩
    · exact ⟨7,.inr (.inr rfl),h⟩
  obtain ⟨r,hs',hr⟩ := hr
  rw [hr] at he
  have hf : (1-r)*(n.total^3+h.second*n.total) = h.product := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hq)
    linear_combination he
  refine ⟨?_,r,hs',hr,hf⟩
  intro hb
  have h₁ : 1-r ≠ 0 := by rcases hs' with rfl|rfl|rfl <;> decide
  rw [hb] at hf
  exact progression_block hs hd (zeroth P hs) hb ((mul_eq_zero.mp hf).resolve_left h₁)

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
