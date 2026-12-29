module

public import Cyc22PaleyBandEightTieExceptional

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.Parity
  renaming panel_of_card → panel_order

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

open BandSeven.Parity

variable {p n : Panel} {h : Three}

theorem distinct_keys {v s : F} (hv : v ≠ 0) :
    removeFifth v ≠ exceptional s := by
  intro he
  have hp : s ∈ removeFifth v := by rw [he,exceptional_mem]; exact .inl rfl
  have hm : -s ∈ removeFifth v := by
    rw [he,exceptional_mem]
    exact .inr (.inr (.inl rfl))
  have ht : s^5 = (-s)^5 := (gap_mem.mp hp).1.trans (gap_mem.mp hm).1.symm
  exact mul_ne_zero (show (2:F) ≠ 0 by decide) (pow_ne_zero 5 hv)
    (by linear_combination ht - 2*(gap_mem.mp hp).1)

theorem offset_cut (hs : h.total = 0) (d : Tableau p.points h.sites n.points)
    (m : Law p h n.points) (hn : p.total ≠ 0) :
    ∃ z e : F, SignPair h.sites n.points z e ∧
      (p.points = removeFifth (-p.total) ∨ (p.points = exceptional p.total ∧ z = 0)) := by
  obtain ⟨c,hc⟩ := panel_order d.column.1
  have h₁ := (mul_eq_zero.mp m.one).resolve_left hn
  obtain ⟨z,e,hh,he⟩ := sign_pair_at hs d.apart hc.symm m.zero h₁
  have hμ := no_three_zeros hs d.apart hc.symm m.zero h₁
  have hv := (mul_eq_zero.mp m.two).resolve_right hμ
  rw [h2] at hv
  have h₂ : qa p = p.total^2 := (sub_eq_zero.mp hv).symm
  refine ⟨z,e,hh,?_⟩
  rcases cross_alternative d.nz hn h₂ with h₃|⟨h₃,h₄⟩
  · exact .inl (gap_exact (punctured d.nz hn h₂ h₃))
  right
  have hh₃ : h3 p ≠ 0 := by
    rw [h3,h₂,h₃]
    intro hz
    apply mul_ne_zero (show (-2:F) ≠ 0 by decide) (pow_ne_zero 3 hn)
    linear_combination hz
  have hm := m.three
  rw [h₁,mul_zero,mul_zero,sub_zero,add_zero] at hm
  have h₀ := (mul_eq_zero.mp hm).resolve_left hh₃
  exact ⟨exceptional_eq h₂ h₃ h₄,forced_center hs d.apart hc.symm h₁ h₀ hh.2.1 he⟩

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
