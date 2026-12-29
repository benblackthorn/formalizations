module

public import Cyc22TwelveSingleSevenProportional
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic

/-! A Frobenius translate simultaneously squares both sides. Only the centre can be exceptional
  away from k=0. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact
open Polynomial

variable {A B Q : Polynomial K} {k : K}

theorem eleventh (k : K) :
    (X + C k : Polynomial K)^11 = X^11 + C k := by
  have h : k^11 = k := ZMod.pow_card k
  rw [add_pow_char (p := 11), ← map_pow, h]

theorem translated_square (ha : X*A^2 = X^11*Q + C k*Q)
    (hb : X*B^2 = X*Q + C k*Q) :
    A^2 = ((X + C k)^5 * B)^2 := by
  apply mul_left_cancel₀ (X_ne_zero (R := K))
  calc
    X*A^2 = (X^11 + C k)*Q := ha.trans (add_mul _ _ _).symm
    _ = (X + C k)^10 * ((X + C k)*Q) := by
      rw [← eleventh, pow_succ (X + C k) 10, mul_assoc]
    _ = (X + C k)^10 * (X*B^2) := by rw [hb, add_mul]
    _ = _ := by ring

theorem exceptional_root (hb : X*B^2 = X*Q + C k*Q) (hk : k ≠ 0) :
    B.eval (-k) = 0 := by
  have he := congrArg (fun W : Polynomial K => W.eval (-k)) hb
  change (X*B^2).eval (-k) = (X*Q + C k*Q).eval (-k) at he
  rw [← add_mul, eval_mul, eval_X, eval_pow, eval_mul, eval_add, eval_X,
    eval_C, neg_add_cancel, zero_mul] at he
  by_contra hn
  exact mul_ne_zero (neg_ne_zero.mpr hk) (pow_ne_zero 2 hn) he

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
