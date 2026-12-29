module

public import Cyc22DigitsLabelCentralFlatQuadAntiderivative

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

/-- Convolution of the primitive row with the interpolated coefficient row. -/
abbrev peel (a : CoeffRow) := conv (primitiveRow a) tuner
/-- Ratio of the two unit-frequency prices for the reduction. -/
abbrev turn (q : C22ProjectiveRoot) := priceAt q 1 tuner / priceAt q 1 dash

theorem peel_price (q : C22ProjectiveRoot) (h : jet a 0 = 0) :
    priceAt q 1 (peel a) = turn q * priceAt q 1 a := by
  apply mul_right_cancel₀ (dash_live q)
  rw [peel,price_conv,turn]
  calc
    _ = priceAt q 1 tuner * (priceAt q 1 (primitiveRow a) * priceAt q 1 dash) := by ring
    _ = _ := by rw [primitive_price q h,div_mul_eq_mul_div,div_mul_cancel₀ _ (dash_live q)]

theorem peel_jet (q : C22ProjectiveRoot) (h : jet a 0 = 0) (hn : n < 9) :
    jet (peel a) n = jet a (n+1) := by
  have hx : priceAt q 1 (conv (primitiveRow a) dash) = priceAt q 1 a := by
    rw [price_conv,primitive_price q h]
  rw [← jet_same hx (show n+1 < 10 by omega),jet_tail _ _ (by omega : n < 10) dash_zero,
    peel,jet_prod _ _ (by omega : n ≤ 10)]
  exact Finset.sum_congr rfl fun i _ => by rw [tuned (n := n-i) (by omega)]

/-- Iterate the primitive-row convolution the specified number of times. -/
@[expose] def peelN : ℕ → CoeffRow → CoeffRow
  | 0,a => a
  | i+1,a => peelN i (peel a)

/-- Vanishing of all jets below a given order. -/
abbrev OrderAtLeast (a : CoeffRow) (i : ℕ) := ∀ j, j < i → jet a j = 0

theorem order_step (q : C22ProjectiveRoot) (h : OrderAtLeast a (i+1)) (hi : i < 9) :
    OrderAtLeast (peel a) i := by
  intro j hj
  rw [peel_jet q (h 0 (by omega)) (hj.trans hi),h _ (by omega)]

theorem peelN_jet (q : C22ProjectiveRoot) (h : OrderAtLeast a i) (hn : i+n < 10) :
    jet (peelN i a) n = jet a (i+n) := by
  induction i generalizing a with
  | zero => rw [peelN,zero_add]
  | succ i ih =>
    rw [peelN,ih (order_step q h (by omega)) (by omega),
      peel_jet q (h 0 (by omega)) (show i+n < 9 by omega)]
    rw [show i+n+1 = i+1+n by omega]

theorem peelN_price (q : C22ProjectiveRoot) (h : OrderAtLeast a i) (hi : i ≤ 9) :
    priceAt q 1 (peelN i a) = turn q ^ i * priceAt q 1 a := by
  induction i generalizing a with
  | zero => rw [peelN,pow_zero,one_mul]
  | succ i ih =>
    rw [peelN,ih (order_step q h (by omega)) (by omega),
      peel_price q (h 0 (by omega)),pow_succ,mul_assoc]

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
