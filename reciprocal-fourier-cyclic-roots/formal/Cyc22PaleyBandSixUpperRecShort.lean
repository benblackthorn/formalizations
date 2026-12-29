module

public import Cyc22PaleyBandSixUpperRules
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

theorem rule_two (v : IntegralDual ({1,-1} : Keys)) (w : Weights) :
    TwoRule (pick v w) := by
  have hL : ({1,-1} : Keys).card = 2 := by decide
  refine ⟨stop_of v w hL,?_⟩
  intro j hj n hn hs
  have he : n < 11 := by omega
  have hr : n < ({1,-1} : Keys).card+j := by omega
  rw [unpaid v w he,← calibrated v w (d := 2) he hr hn,power_sum,power_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hu : x^2 = 1 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl <;> ring
  rw [show x^n=x^(n-2) by
    calc
      _ = x^2*x^(n-2) := by rw [← pow_add,show 2+(n-2)=n by omega]
      _ = _ := by rw [hu,one_mul]]

theorem rule_one (v : IntegralDual ({0} : Keys)) (w : Weights) (hw : w 0 = 1) :
    OneRule (pick v w) := by
  constructor
  · exact fun j hj => head_of v w (r := 0) (by simp) hw j (by omega)
  · intro j n hn
    rw [pick,power_sum,Finset.sum_singleton,zero_pow hn.ne',mul_zero,zero_div]

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
