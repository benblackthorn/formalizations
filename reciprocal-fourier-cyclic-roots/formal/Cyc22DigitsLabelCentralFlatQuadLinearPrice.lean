module

public import Cyc22DigitsLabelCentralFlatQuadMixed
import Mathlib.Tactic.IntervalCases

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

theorem prod_start (a b : CoeffRow) :
    jet (conv a b) 0 = jet a 0 * jet b 0 := by
  rw [jet_prod a b (show 0 ≤ 10 by decide)]
  simp

theorem prod_one (a b : CoeffRow) :
    jet (conv a b) 1 = jet a 0 * jet b 1 + jet a 1 * jet b 0 := by
  rw [jet_prod a b (show 1 ≤ 10 by decide)]
  simp [Finset.sum_range_succ]

theorem prod_next (a b : CoeffRow) (hn : 0 < n) (hk : n ≤ 3)
    (ha : 1 < n → jet a 1 = 0) (hb : 1 < n → jet b 1 = 0) :
    jet (conv a b) n = jet a 0 * jet b n + jet a n * jet b 0 := by
  rcases eq_or_lt_of_le (show 1 ≤ n by omega) with he|he
  · subst n
    exact prod_one a b
  specialize ha he
  specialize hb he
  rw [jet_prod a b (show n ≤ 10 by omega)]
  interval_cases n <;>
    simp [Finset.sum_range_succ,ha,hb]

theorem tally_start (x y z : CoeffRow) :
    jet (tally3 x y z) 0 = jet x 0 * jet y 0 * jet z 0 := by
  rw [tally3,prod_start,prod_start,mul_assoc]

/-- First variation of a product of three factors. -/
abbrev delta (x y z u v w : F) := u*y*z + x*v*z + x*y*w

theorem tally_next (x y z : CoeffRow) (hn : 0 < n) (hk : n ≤ 3)
    (hx : 1 < n → jet x 1 = 0) (hy : 1 < n → jet y 1 = 0)
    (hz : 1 < n → jet z 1 = 0) :
    jet (tally3 x y z) n =
      delta (jet x 0) (jet y 0) (jet z 0) (jet x n) (jet y n) (jet z n) := by
  have hp (h : 1 < n) : jet (conv y z) 1 = 0 := by
    rw [prod_one,hy h,hz h,mul_zero,zero_mul,add_zero]
  rw [tally3,prod_next x _ hn hk hx hp,prod_next y z hn hk hy hz,prod_start,delta]
  ring

theorem volume_start (M : Grid3 CoeffRow) :
    jet (integralVolume M) 0 = volume (atJet M 0) := by
  simp only [integralVolume,jet_add,jet_sub,tally_start,volume,br,atJet]
  ring

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
