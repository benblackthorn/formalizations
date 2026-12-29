module

public import RFT31P17Literal

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre

open P17

/-- Permutation of time by multiplication by three, with inverse multiplication by nine. -/
def triple : Time ≃ Time where
  toFun i := 3 * i
  invFun i := 9 * i
  left_inv i := by
    change 9 * (3 * i) = i
    rw [← mul_assoc, show (9 : Time) * 3 = 1 by decide, one_mul]
  right_inv i := by
    change 3 * (9 * i) = i
    rw [← mul_assoc, show (3 : Time) * 9 = 1 by decide, one_mul]

theorem triple_digit (j : Time) : digit (3 * j) = digit j := by
  refine time_cases (P := fun i => digit (3 * i) = digit i) ?_ j
  intro i
  fin_cases i <;> rfl

theorem triple_bit (j : Time) : raised (3 * j) = raised j := by
  refine time_cases (P := fun i => raised (3 * i) = raised i) ?_ j
  intro i
  fin_cases i <;> rfl

theorem triple_sample (ξ u : ℂ) (j : Time) : sample ξ u (3 * j) = sample ξ u j := by
  simp only [sample, bit, triple_digit, triple_bit]

theorem triple_lag (ξ u v : ℂ) (h : Time) : lag ξ u v (3 * h) = lag ξ u v h := by
  symm
  refine Fintype.sum_equiv triple _ _ ?_
  intro j
  change _ = sample ξ u (3 * j + 3 * h) * sample (ξ ^ 2) v (3 * j)
  rw [← mul_add, triple_sample, triple_sample]

theorem triple_zero (h : Time) : 3 * h = 0 ↔ h = 0 := by
  constructor
  · intro he
    apply triple.injective
    change 3 * h = 3 * (0 : Time)
    rw [he, mul_zero]
  · intro he
    rw [he, mul_zero]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre
