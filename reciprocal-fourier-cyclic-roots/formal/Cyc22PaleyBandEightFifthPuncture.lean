module

import Cyc22IntegralDual
public import Cyc22PaleyBandEightFifthLevel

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

open BandSeven.Parity

/-- A whole fifth-power level, with exactly one specified deletion. -/
abbrev Punctured (K : Keys) (v : F) : Prop :=
  v ≠ 0 ∧ ∀ x : F, x ∈ K ↔ x^5 = v^5 ∧ x ≠ v

theorem punctured {p : Panel} (hz : 0 ∉ p.points) (hs : p.total ≠ 0)
    (h₂ : qa p = p.total^2) (h₃ : qb p = -(p.total^3)) :
    Punctured p.points (-p.total) := by
  have h₄ := constant_term hz h₂ h₃
  refine ⟨neg_ne_zero.mpr hs,fun x => ?_⟩
  have hf : (x+p.total)*((x-p.a)*(x-p.b)*(x-p.c)*(x-p.d)) =
      x^5 - (-p.total)^5 := by
    have hg : (x-p.a)*(x-p.b)*(x-p.c)*(x-p.d) =
        x^4-p.total*x^3+qa p*x^2+qb p*x+qc p := by
      unfold Panel.total qa qb qc
      ring
    rw [hg,h₂,h₃,h₄]
    ring
  constructor
  · intro hx
    have he := quartic p hx
    rw [h₂,h₃,h₄] at he
    constructor
    · linear_combination (x+p.total)*he
    · intro h
      rw [h] at he
      apply mul_ne_zero (show (5:F) ≠ 0 by decide) (pow_ne_zero 4 hs)
      linear_combination he
  · rintro ⟨he,hn⟩
    have hg : x + p.total ≠ 0 := by
      intro h
      apply hn
      linear_combination h
    rw [he,sub_self] at hf
    have hc := (mul_eq_zero.mp hf).resolve_left hg
    rw [Panel.mem]
    simpa only [mul_eq_zero,sub_eq_zero,or_assoc] using hc

theorem row_cut {K : Keys} {h n : Three} {q : C22ProjectiveRoot}
    (s : Sides K h.sites n.sites) (g : Circuit q K h.sites n.sites)
    (hs : h.total = 0) (hz : (∑ k ∈ K, k) ≠ 0) :
    Punctured K (-(∑ k ∈ K, k)) ∧ flux h n 0 = 0 ∧ flux h n 1 = 0 := by
  obtain ⟨p,rfl⟩ := panel_of_card s.four
  have hu : (∑ k ∈ p.points, k) = p.total := p.sum (fun k => k)
  rw [hu] at hz ⊢
  obtain ⟨u⟩ := integral_dual p.points
  obtain ⟨b,v,P⟩ := recover_inlet p.card s.three g u
  obtain ⟨h₀,h₁,h₂,h₃⟩ := nonzero_grade P hs s.apart hz
  exact ⟨punctured s.nz hz h₂ h₃,h₀,h₁⟩

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
