module

public import RFT31SixSiteStatement
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Six

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation ℂ Γ} {I J K : Finset Site} {z : Site → ℂ} {u : ℂ}

theorem positiveTwo (v : Valuation ℂ Γ) : 0 < v 2 :=
  v.pos_iff.mpr (by norm_num)

theorem positiveFour (v : Valuation ℂ Γ) : 0 < v 4 :=
  v.pos_iff.mpr (by norm_num)

theorem smallFour (h : v 2 < 1) : v 4 < v 2 := by
  rw [show (4 : ℂ) = 2*2 by norm_num, map_mul]
  exact mul_lt_of_lt_one_right (positiveTwo v) h

theorem threeUnit (h : v 2 < 1) : v 3 = 1 := by
  rw [show (3 : ℂ) = 2+1 by norm_num, v.map_add_eq_of_lt_right
    (show v 2 < v 1 by rw [map_one]; exact h), map_one]

theorem sixSize (h : v 2 < 1) : v 6 = v 2 := by
  rw [show (6 : ℂ) = 2*3 by norm_num, map_mul, threeUnit h, mul_one]

theorem twentyFourSmall (h : v 2 < 1) : v 24 ≤ 1 := by
  rw [show (24 : ℂ) = 4*6 by norm_num, map_mul, sixSize h]
  exact le_trans (mul_lt_of_lt_one_left (positiveTwo v)
    ((smallFour h).trans h)).le h.le

theorem colorUnit (v : Valuation ℂ Γ) (h : u^3 = 1) : v u = 1 := by
  apply (pow_left_inj₀ zero_le zero_le (by decide : (3 : ℕ) ≠ 0)).mp
  rw [← map_pow, h, map_one, one_pow]

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Six
