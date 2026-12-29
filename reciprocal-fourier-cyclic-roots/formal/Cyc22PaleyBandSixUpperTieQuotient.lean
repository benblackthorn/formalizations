module

public import Cyc22PaleyBandSixUpperTieOpposites

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

namespace Tied

variable (m b d : F)

/-- Constant coefficient of the sextic divider for the tied case. -/
abbrev c₀ := m^6-22*m^3*b+b^2-2*m*d
/-- Linear coefficient of the sextic divider for the tied case. -/
abbrev c₁ := m^5-15*m^2*b-d
/-- Quadratic coefficient of the sextic divider for the tied case. -/
abbrev c₂ := m^4-8*m*b
/-- Cubic coefficient of the sextic divider for the tied case. -/
abbrev c₃ := m^3-b

/-- Monic sextic divider with geometric leading coefficients. -/
abbrev divider (x : F) :=
  x^6+m*x^5+m^2*x^4+c₃ m b*x^3+c₂ m b*x^2+c₁ m b d*x+c₀ m b d

/-- Low product coefficient at degree 1 in the sextic divider test. -/
abbrev low₁ := 6*m*b*c₀ m b d+d*c₁ m b d+1
/-- Low product coefficient at degree 2 in the sextic divider test. -/
abbrev low₂ := b*c₀ m b d+6*m*b*c₁ m b d+d*c₂ m b
/-- Low product coefficient at degree 3 in the sextic divider test. -/
abbrev low₃ := b*c₁ m b d+6*m*b*c₂ m b+d*c₃ m b
/-- Low product coefficient at degree 4 in the sextic divider test. -/
abbrev low₄ := -m*c₀ m b d+b*c₂ m b+6*m*b*c₃ m b+d*m^2

/-- Only the constant and fourth coefficient will be needed.
Everything is homogeneous before using the field characteristic. -/
theorem divider_cut {M : Keys} (hm : M.card = 5)
    (h : Quintic M m 0 b (6*m*b) d) :
    d*c₀ m b d = 0 ∧ low₄ m b d = 0 := by
  have h' := quartic_cut hm (d*c₀ m b d) (low₁ m b d) (low₂ m b d)
    (low₃ m b d) (low₄ m b d) (by
      intro x hx
      have e : x^5-m*x^4+b*x^2+6*m*b*x+d = 0 := by rw [h x hx]; ring
      calc
        _ = (x^5-m*x^4+b*x^2+6*m*b*x+d)*divider m b d x-x^11+x := by
          simp only [low₁,low₂,low₃,low₄,divider,c₀,c₁,c₂,c₃]
          ring
        _ = 0 := by rw [e,(show ∀ t : F, t^11 = t by decide) x]; ring)
  exact ⟨h'.1,h'.2.2.2.2⟩

theorem fourth_cut (hn : m ≠ 0) (h : low₄ m b d = 0) :
    (m^3+2*b)^2 = 3*m*d := by
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (neg_ne_zero.mpr hn)
  rw [mul_zero,← h]
  refine Reduce.eleven (-3*m^4*b+m*b^2) ?_
  simp only [low₄,c₀,c₂,c₃]
  ring

end Tied

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
