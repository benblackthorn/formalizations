module

public import Cyc22TwelveEntry

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- The original first normalized mixed coefficient at each exclusive N
key. The inverse five-row alternant uses −Z; the minority two-row
alternant uses Y and the original repeated h, with the opposite sign. -/
@[expose] def oneRepeatMixedCoefficient (sumZ sumY sumH h v : K) : K :=
  -sumZ*(sumH+v)/5+sumY*(h+v)/2

/-- Exact scalar endpoint of the two physical absolute grades 11 and 12.
Neither admissibility nor positivity is proved by passing these two
necessary coefficients. No assumption about X∩Y is used. -/
theorem oneRepeat_mean_of_absolute_grades
    (sumX sumY sumZ sumH h l r L₀ L₁ : K)
    (distinct : l ≠ r) (live : L₀ ≠ 0) (complement : sumZ = -sumX)
    (g11 : L₀+L₁ = 0)
    (g12 : L₀*oneRepeatMixedCoefficient sumZ sumY sumH h l +
      L₁*oneRepeatMixedCoefficient sumZ sumY sumH h r = 0) :
    sumX/6 = sumY/2 := by
  have b : L₀*(oneRepeatMixedCoefficient sumZ sumY sumH h l-
      oneRepeatMixedCoefficient sumZ sumY sumH h r)=0 := by
    linear_combination g12-oneRepeatMixedCoefficient sumZ sumY sumH h r*g11
  have equal := (mul_eq_zero.mp b).resolve_left live
  have slope : (l-r)*(-sumZ/5+sumY/2)=0 := by
    unfold oneRepeatMixedCoefficient at equal
    simp only [div_eq_mul_inv] at equal ⊢
    linear_combination equal
  have m := (mul_eq_zero.mp slope).resolve_left (sub_ne_zero.mpr distinct)
  rw [complement, neg_neg] at m
  rw [show (6 : K) = -5 by decide, div_neg_eq_neg_div]
  linear_combination -m

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight
