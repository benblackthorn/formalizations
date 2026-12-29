module

import Cyc22EraseSplitPower
import Cyc22RestNonsquare
public import Cyc22PaleyBandEightFifthCubicScale

public section

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic
  renaming fermat → power_eleven
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble
  renaming tenth_power → power_ten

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

variable {a b c x r v : F}

theorem no_quad (h : a*x^2+b*x+c=0) (hn : (b^2-4*a*c)^5 = -1) : False := by
  let z := 2*a*x+b
  have he : z^2=b^2-4*a*c := by
    dsimp only [z]
    linear_combination 4*a*h
  have ht : z^10 = -1 := by rw [show 10=2*5 from rfl,pow_mul,he,hn]
  have hz : z ≠ 0 := by
    intro he'
    rw [he'] at ht
    exact (by decide : (0:F)^10 ≠ -1) ht
  exact (by decide : (1:F) ≠ -1) ((power_ten hz).symm.trans ht)

theorem reduced (h : x^3+x=c) :
    (c^3-4*c)*x^2+(6*c^2-2)*x+(c-3*c^3) = 0 := by
  linear_combination power_eleven x -
    (x*(x^7-x^5+c*x^4+x^3-2*c*x^2+(c^2-1)*x+3*c)+(1-3*c^2))*h

theorem value_for (h : (1-r)*(x^3+x)=2) (hn : 1-r ≠ 0)
    (hv : (1-r)*v = 2) : x^3+x=v := mul_left_cancel₀ hn (h.trans hv.symm)

theorem first_sum (hr : Ratio r) (h : (1-r)*(x^3+x) = 2) : r = 9 ∧ x = 3 := by
  rcases hr with rfl|rfl|rfl
  · have ht := value_for (v := 8) h (by decide) (by decide)
    have hu : (x-3)*(1*x^2+3*x+10)=0 := by
      have char11 : (11 : F) = 0 := by decide
      linear_combination ht - 2*char11
    refine ⟨rfl,sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_right ?_)⟩
    exact fun he => no_quad he (by decide)
  · have ht := value_for (v := 5) h (by decide) (by decide)
    exact (no_quad (reduced ht) (by decide)).elim
  · have ht := value_for (v := 7) h (by decide) (by decide)
    exact (no_quad (reduced ht) (by decide)).elim

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
