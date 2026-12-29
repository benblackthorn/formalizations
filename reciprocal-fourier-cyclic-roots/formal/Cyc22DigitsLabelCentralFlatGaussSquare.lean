module

public import Cyc22DigitsLabelCentralGauss
import Cyc22DigitsLabelCentralFlatSynthesis
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open C22Digits.Center (sign sign_neg gauss gauss_eval scale alternatives)
attribute [local instance] primeFact

variable (q : C22ProjectiveRoot)

/-- No choice of square root or numerical embedding. -/
theorem gauss_square : (gauss q)^2 = -11 := by
  have hs (r : F) : ft q sign r = sign r * gauss q := by
    rw [ft_wave,← gauss_eval]
    exact Finset.sum_congr rfl fun x _ => by rw [mul_comm r x]
  have h₁ : sign 1 = 1 := by simp [sign]
  have h : -(gauss q)^2 = 11 := by
    calc
      _ = (sign (-1) * gauss q) * gauss q := by rw [sign_neg,h₁]; ring
      _ = synth q (ft q sign) 1 := by
        rw [← gauss_eval,Finset.sum_mul,synth]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hs,mul_neg_one,mul_one]
        ring
      _ = 11 := by rw [synth_ft,h₁,mul_one]
  exact neg_eq_iff_eq_neg.mp h

theorem scale_square {a : F} (ha : a ≠ 0) : (scale q a)^2 = -11 := by
  rw [scale,mul_pow,gauss_square]
  rcases alternatives ha with h|h <;> rw [h] <;> ring

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
