module

public import Cyc22PaleyBandEightTieRational

public section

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

variable {p : Panel} {w b k l : F}

/-- Three alternative coefficient relations for the tied case. -/
abbrev Mode (b l w k : F) : Prop :=
  w = -4*b ∨ w = 2*b ∨ (w = -2*b ∧ k = 7*l)

theorem seventh_skew (hz : 0 ∉ p.points) (hs : p.total = 0)
    (he : qc p = 7*(qa p)^2) : qb p ≠ 0 := by
  intro hn
  have hu := (quartic_pieces hz hs).2
  rw [hn,he] at hu
  apply mul_ne_zero (show (29:F) ≠ 0 by decide) (pow_ne_zero 4 (qlive hz hs).2)
  linear_combination hu

theorem weight_mode (hz : 0 ∉ p.points) (hs : p.total = 0)
    (h₃ : qb p*(k-7*l) = 0)
    (h₄ : ((qa p)^2-qc p)*w+(3*(qa p)^2+qc p)*b = 0) : Mode b l w k := by
  have hn := pow_ne_zero 2 (qlive hz hs).2
  have he : (11:F) = 0 := by decide
  rcases ratio_either hz hs with h|h|h <;> rw [h] at h₄
  · left
    apply mul_left_cancel₀ (mul_ne_zero (show (-8:F) ≠ 0 by decide) hn)
    linear_combination h₄ - 4*b*(qa p)^2*he
  · right; left
    apply mul_left_cancel₀ (mul_ne_zero (show (-4:F) ≠ 0 by decide) hn)
    linear_combination h₄
  · right; right
    refine ⟨?_,sub_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_left (seventh_skew hz hs h))⟩
    apply mul_left_cancel₀ (mul_ne_zero (show (-6:F) ≠ 0 by decide) hn)
    linear_combination h₄ - 2*b*(qa p)^2*he

theorem rate_laws {h : Three} {n : Panel}
    (hs : p.total = 0) (hz : 0 ∉ p.points) (law : Law p h n.points)
    (h₁ : tide h n.points 1 ≠ 0) (hk : tide h n.points 3 = k*tide h n.points 1)
    (hw : tide h n.points 4 = w*tide h n.points 1) :
    Mode h.product h.second w k ∧ qb p*(k-7*h.second)=0 := by
  obtain ⟨_,h₃,h₄⟩ := law.center hs
  rw [hk] at h₃
  rw [hw] at h₄
  have hh₃ : qb p*(k-7*h.second) = 0 := by
    apply mul_right_cancel₀ h₁
    linear_combination h₃
  refine ⟨weight_mode hz hs hh₃ ?_,hh₃⟩
  apply mul_right_cancel₀ h₁
  linear_combination h₄

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
