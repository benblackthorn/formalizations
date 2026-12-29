module

public import Cyc22TwelveSingleSevenSign
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Operations

/-! At least eight signed agreements identify the centre, without a correlation or sign table. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact
open Polynomial

theorem identify_at {k l e : K} (he : e ≠ 0)
    (h : ∀ v : K, v ≠ 0 → v ≠ -k → v ≠ -l → chi (v+k) = chi (e*(v+l))) :
    k = l := by
  let M := (Finset.univ : Finset K) \ {0,-k,-l}
  have hM : 8 ≤ M.card := common_domain k l
  have heq : (X + C k)^5 = (C e * (X + C l))^5 := by
    refine eq_of_natDegree_lt_card_of_eval_eq' _ _ M ?_ ?_
    · intro v hv
      have hd := (Finset.mem_sdiff.mp hv).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
      rw [eval_pow, eval_add, eval_X, eval_C, eval_pow, eval_mul, eval_C,
        eval_add, eval_X, eval_C]
      exact fifth_of_chi (fun hh => hd.2.1 (by
        calc v = v+k-k := (add_sub_cancel_right v k).symm
             _ = -k := by rw [hh, zero_sub])) (h v hd.1 hd.2.1 hd.2.2)
    · have hl := natDegree_C_mul_le e (X + C l)
      rw [natDegree_X_add_C] at hl
      rw [natDegree_pow, natDegree_X_add_C, natDegree_pow]
      omega
  have hx := congrArg (fun W : Polynomial K => W.eval (-k)) heq
  change ((X+C k)^5).eval (-k) = ((C e * (X+C l))^5).eval (-k) at hx
  rw [eval_pow, eval_add, eval_X, eval_C, neg_add_cancel,
    zero_pow (by decide : (5 : ℕ) ≠ 0), eval_pow, eval_mul, eval_C, eval_add,
    eval_X, eval_C, neg_add_eq_sub] at hx
  by_contra hn
  exact pow_ne_zero 5 (mul_ne_zero he (sub_ne_zero.mpr (Ne.symm hn))) hx.symm

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
