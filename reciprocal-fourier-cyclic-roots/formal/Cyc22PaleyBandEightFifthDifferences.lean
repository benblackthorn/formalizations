module

import Cyc22SixSingleCubic
public import Cyc22PaleyBandEightFifthCenterOrder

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

variable {A B D E x y z : F}

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle
  renaming cubic_root → slope_zero

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle
  renaming second_difference → curve_zero

theorem quartic_comparison (p : Panel)
    (h : ∀ t ∈ p.points, A*t^3+B*t^2+D*t+E = 0) :
    A = 0 ∧ B = 0 := by
  have ha := h p.a ((p.mem _).mpr (.inl rfl))
  have hb := h p.b ((p.mem _).mpr (.inr (.inl rfl)))
  have hc := h p.c ((p.mem _).mpr (.inr (.inr (.inl rfl))))
  have hd := h p.d ((p.mem _).mpr (.inr (.inr (.inr rfl))))
  have h₁ := curve_zero p.ab p.ac p.bc ha hb hc
  have h₂ := curve_zero p.ab p.ad p.bd ha hb hd
  have h₃ : A = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr p.cd)
    linear_combination h₁ - h₂
  rw [h₃,zero_mul,zero_add] at h₁
  exact ⟨h₃,h₁⟩

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
