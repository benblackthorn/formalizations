module

public import Cyc22PaleyEightNoSpareRepeatOrderThree

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace Repeated

open FiveCut FourCut

open CentralFold.QuadJets.Seven.Sixth

/-- The unknown fourth centered term is not dropped. It will cancel
only when the same two centered quartets are compared. -/
theorem term_four (A B : Triple) (x : F) :
    24*(termAt A B x).coeff 4 =
      x^4 + 84*x^2*A.q*B.q + 96*x*A.u*B.u + 24*schur A B 4 := by
  rw [termAt,Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    show 4-0 = 4 by rfl,show 4-1 = 3 by rfl,show 4-2 = 2 by rfl,
    show 4-3 = 1 by rfl,show 4-4 = 0 by rfl]
  have e : (exponential x).coeff 4 = x^4 / 24 := by
    rw [exponential,packet_get _ (by decide : 4 ≤ 6)]
    rw [show (((4:ℕ).factorial : ℕ) : F) = 24 by decide]
  rw [(exponential_jet x).start,(exponential_jet x).slope,(exponential_jet x).second,e]
  simp (disch := decide) only [packet_get,schur]
  linear_combination mul_div_cancel₀ (x^4) (by decide : (24:F) ≠ 0) +
    42*A.q*B.q*twice_div (x^2)

theorem before_center (t : Quartet) (m : CentralFold.TripleJets.Labels) (x : F) :
    24*gap t m 4 x = weight m x *
      ((8*(phase t)^3+8*phase t)*x^4 +
        336*phase t*square t*x^2*(datum (border m x)).q +
        192*cube t*x*(datum (border m x)).u) := by
  have a := term_four (FiveCut.profile t) (datum (border m x)) (argument t 1*x)
  have b := term_four (FiveCut.profile t) (datum (border m x)) (argument t (-1)*x)
  rw [gap,value_at,value_at]
  unfold phase square cube
  unfold argument at a b ⊢
  linear_combination weight m x*(a-b)

end Repeated

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
