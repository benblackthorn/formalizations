module

public import Cyc22PaleyPairedFour
public import Cyc22PaleyPairedFive
public import Cyc22PaleyPairedSix
public import Cyc22PaleyCrossSix

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

variable {P N T : Keys} {t u v d : F}

theorem first_minor (h : ShiftOrders P N T d) (hd : d ≠ 0)
    (ht : t ∈ T) (hu : u ∈ T) (hv : v ∈ T) (hs : threeVD t u v ≠ 0) :
    wordPower P N 1 * wordPower P N 3 = wordPower P N 2 * wordPower P N 2 := by
  have he := h t ht u hu v hv 4
  rw [paired_order_four,(cross_four t u v d).1,(cross_four t u v d).2] at he
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by decide : (12 : F) ≠ 0) hd) hs)
  rw [mul_zero]
  calc
    _ = -(4 * -(3*d*threeVD t u v) * (wordPower P N 1 * wordPower P N 3) +
          6 * (2*d*threeVD t u v) * (wordPower P N 2 * wordPower P N 2)) := by ring
    _ = 0 := by rw [he,neg_zero]

theorem second_minor (h : ShiftOrders P N T d) (hd : d ≠ 0) (ht : t ∈ T)
    (hu : u ∈ T) (hv : v ∈ T) (hs : threeVD t u v ≠ 0) (hl : shiftedLinear t u v d ≠ 0) :
    wordPower P N 1 * wordPower P N 4 = wordPower P N 2 * wordPower P N 3 := by
  have he := h t ht u hu v hv 5
  rw [paired_order_five,(cross_five t u v d).1,(cross_five t u v d).2] at he
  apply sub_eq_zero.mp
  apply mul_left_cancel₀
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide : (10 : F) ≠ 0) hd) hs) hl)
  rw [mul_zero]
  calc
    _ = -(5 * -(2*d*threeVD t u v*shiftedLinear t u v d) *
          (wordPower P N 1 * wordPower P N 4) +
          10 * (d*threeVD t u v*shiftedLinear t u v d) *
          (wordPower P N 2 * wordPower P N 3)) := by ring
    _ = 0 := by rw [he,neg_zero]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
