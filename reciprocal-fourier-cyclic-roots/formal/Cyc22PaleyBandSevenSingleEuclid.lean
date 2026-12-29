module

public import Cyc22PaleyBandSevenSingleScalar

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

variable {p : F}

/-- These are consequences in the scalar coefficient p. No extraction
of a site, trial of a root or nonzero assumption on p is needed. -/
theorem straight_stop (h : quart 3 0 4 p = 0) (j : cubic 3 0 4 p = 0) : False := by
  have hx : p*(p^2-2) = 0 := by
    unfold cubic at j
    have char11 : (11 : F) = 0 := by decide
    linear_combination -j + (2*p^3+p)*char11
  rcases mul_eq_zero.mp hx with he|he
  · subst p
    exact (by decide : quart 3 0 4 0 ≠ 0) h
  apply (show (127:F) ≠ 0 by decide)
  unfold quart at h
  linear_combination h - (4*p^2+26)*he

theorem gap_zero (h : quart 6 0 4 p = 0) (j : cubic 6 0 4 p = 0) : p = 0 := by
  have hx : p*(-2*p^2+7) = 0 := by
    unfold cubic at j
    have char11 : (11 : F) = 0 := by decide
    linear_combination j - (4*p^3+3*p)*char11
  refine (mul_eq_zero.mp hx).resolve_right fun he => ?_
  apply (show (439:F) ≠ 0 by decide)
  unfold quart at h
  linear_combination h + (2*p^2+25)*he

theorem fifth_stop (h : quart 4 5 0 p = 0) (j : cubic 4 5 0 p = 0) : False := by
  have hz : (11:F) = 0 := by decide
  have l : p^4+6*p^2+p+6 = 0 := by
    unfold quart at h
    linear_combination 3*h - (p^4+6*p^2+4*p+30)*hz
  have m : p^3+5*p^2-p+2 = 0 := by
    unfold cubic at j
    linear_combination 2*j - (5*p^3+5*p^2+3*p+18)*hz
  have r : p^2-5*p-5 = 0 := by
    linear_combination (p-5)*m - l + (3*p^2-p+1)*hz
  have s : p+3 = 0 := by linear_combination (p-1)*r - m + p^2*hz
  apply (show (19:F) ≠ 0 by decide)
  linear_combination r - (p-8)*s

theorem sixth_stop (h : quart 2 2 6 p = 0) (j : cubic 2 2 6 p = 0) : False := by
  have hz : (11:F) = 0 := by decide
  have l : p^4+3*p^2+7*p+6 = 0 := by
    unfold quart at h
    linear_combination 3*h - (p^4+3*p^2+p+12)*hz
  have m : p^3+4*p^2+7*p+3 = 0 := by
    unfold cubic at j
    linear_combination 4*j - (5*p^3+4*p^2+3*p+7)*hz
  have r : p^2-p+7 = 0 := by
    linear_combination l - (p-4)*m - (p^2+3*p+1)*hz
  have s : p-2 = 0 := by
    apply mul_left_cancel₀ (show (5:F) ≠ 0 by decide)
    linear_combination m - (p+5)*r + 2*hz
  apply (show (9:F) ≠ 0 by decide)
  linear_combination r - (p+1)*s

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
