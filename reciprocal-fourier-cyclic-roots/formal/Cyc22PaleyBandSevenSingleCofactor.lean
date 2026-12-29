module

public import Cyc22PaleyBandSevenSingleChartCut
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.FieldTheory.Finite.Basic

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

/-- The degree-four cofactor M of the three-site sign cubic in Q. -/
abbrev outside (A B C p q r x : F) :=
  x^4+p*x^3+sq A p q*x^2+lineP A B p q r*x+cn A B C p q r

theorem moment_full (A B C : F) {n : ℕ} (hn : n ≤ 5) :
    (∑ x : F, x^n * weight A B C x) = 0 := by
  have h (j : ℕ) (hj : j < 10) : (∑ x : F, x^j) = 0 :=
    FiniteField.sum_pow_lt_card_sub_one F j (by rw [ZMod.card]; exact hj)
  calc
    _ = ∑ x : F, (x^(n+4)+A*x^(n+2)+B*x^(n+1)+C*x^n) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [weight,pow_add]
      ring
    _ = 0 := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,h (n+4) (by omega),
        h (n+2) (by omega),h (n+1) (by omega),h n (by omega),mul_zero,add_zero]

theorem outside_full (A B C p q r : F) {n : ℕ} (hn : n ≤ 1) :
    (∑ x : F, x^n * weight A B C x * outside A B C p q r x) = 0 := by
  have h (j : ℕ) (hj : j ≤ 5) := moment_full A B C hj
  calc
    _ = ∑ x : F, (x^(n+4)*weight A B C x + p*(x^(n+3)*weight A B C x) +
        sq A p q*(x^(n+2)*weight A B C x) +
        lineP A B p q r*(x^(n+1)*weight A B C x) +
        cn A B C p q r*(x^n*weight A B C x)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [outside,pow_add]
      ring
    _ = 0 := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,h (n+4) (by omega),
        h (n+3) (by omega),h (n+2) (by omega),h (n+1) (by omega),
        h n (by omega),mul_zero,add_zero]

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
