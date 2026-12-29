module

public import Cyc22PaleySevenFiveFilter

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

variable {q : C22ProjectiveRoot} {g : F} {R : Keys}

theorem twice (q : C22ProjectiveRoot) (g x : F) :
    chi q g (2*x) = chi q g x ^ 2 := by
  rw [two_mul,chi_add,pow_two]

theorem inverse_twice (q : C22ProjectiveRoot) (g x : F) :
    chi q g (-2*x) = (chi q g x)⁻¹ ^ 2 := by
  rw [neg_mul,chi_neg,twice,inv_pow]

/-- Each of the five *actual* normalized frequencies is annihilated.
No formal factorization is applied to frequencies outside the row. -/
theorem root_value (q : C22ProjectiveRoot) (g : F) (hr : R.card = 5) {x : F} (hx : x ∈ R) :
    recur5 (board q g R) 1 (chi q g x) (chi q g x^2) (chi q g x^3)
      (chi q g x^4) (chi q g x^5) = 0 := by
  obtain ⟨a,b,c,d,hs⟩ := sum_at_first hr hx
  simp only [board,traceAt,hs,one_mul,neg_one_mul,chi_add,twice,inverse_twice,chi_neg]
  exact vanish _ _ _ _ _ (chi_unit _ _ _) (chi_unit _ _ _) (chi_unit _ _ _)
    (chi_unit _ _ _) (chi_unit _ _ _)

theorem shift (q : C22ProjectiveRoot) (g t x : F) (n : ℕ) :
    chi q g ((t+(n:F))*x) = chi q g (t*x)*chi q g x^n := by
  rw [add_mul,chi_add,chi_pow]

theorem run_at (hr : R.card = 5) (L : Line q g R) (t : F) :
    recur5 (board q g R) (L.high t) (L.high (t+1)) (L.high (t+2))
      (L.high (t+3)) (L.high (t+4)) (L.high (t+5)) = 0 := by
  calc
    _ = ∑ x ∈ R, (L.a x * chi q g (t*x)) *
          recur5 (board q g R) 1 (chi q g x) (chi q g x^2) (chi q g x^3)
            (chi q g x^4) (chi q g x^5) := by
      simp only [Line.high,spread,recur5,Finset.mul_sum,
        ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h₁ := shift q g t x 1
      have h₂ := shift q g t x 2
      have h₃ := shift q g t x 3
      have h₄ := shift q g t x 4
      have h₅ := shift q g t x 5
      norm_num only [Nat.cast_ofNat,Nat.cast_one] at h₁ h₂ h₃ h₄ h₅
      rw [h₁,h₂,h₃,h₄,h₅]
      ring
    _ = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [root_value q g hr hx,mul_zero]

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
