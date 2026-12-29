module

public import Cyc22TwelveFoldDigits
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Defs

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace Fold
open Polynomial

/-- Leading coefficient ten excludes four common level labels, even for level zero. -/
@[expose] def eliminant (s t : K) : K[X] :=
  monomial 3 10 + monomial 2 (-15) + monomial 1 (9+s-t) + monomial 0 (-3*s-2*t-2)

theorem cubic_bound (s t : K) : (eliminant s t).natDegree ≤ 3 := by
  unfold eliminant
  repeat' apply natDegree_add_le_of_degree_le
  all_goals exact (natDegree_monomial_le _).trans (by decide)

theorem cubic_top (s t : K) : (eliminant s t).coeff 3 = 10 := by
  simp only [eliminant,coeff_add,coeff_monomial_apply]
  simp

theorem cubic_value (s t x : K) : (eliminant s t).eval x =
    5 * (x^5-s) - (x+2)*((x^5-s)-((x-1)^5-t)) := by
  simp only [eliminant,eval_add,eval_monomial]
  ring

theorem no_constant_pair {S : Finset K} (hS : S.card = 4)
    (s t : K) (hs : ∀ x ∈ S, x^5 = s) (ht : ∀ x ∈ S, (x-1)^5 = t) : False := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h : eliminant s t = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S
    · intro x hx
      rw [cubic_value,hs x hx,ht x hx]
      ring
    · rw [hS]
      exact (cubic_bound s t).trans_lt (by decide)
  have hn := cubic_top s t
  rw [h,coeff_zero] at hn
  exact (by decide : (0 : K) ≠ 10) hn

end Fold

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
