module

public import RFT31CyclicSum
public import RFT31CyclicCounts
public import RFT31CyclicCover
public import RFT31CyclicTimesThree
public import RFT31CyclicNegation

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre

open P17

variable {ξ u v : ℂ} {h : Time}

theorem all_lags (hξ : IsPrimitiveRoot ξ 3) (hu : u * v = 1) :
    ∀ h : Time, lag ξ u v h + lag ξ v u h = if h = 0 then 52 else -2 := by
  have hv := (mul_comm v u).trans hu
  have hx := hξ.pow_eq_one
  refine cover (P := fun h => lag ξ u v h + lag ξ v u h =
    if h = 0 then 52 else -2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [lag_zero hx hu, lag_zero hx hv]
    norm_num
  · rw [ite_eq_right (by decide : (1 : Time) ≠ 0)]
    exact ordinary_sum hξ hu count_one
  · rw [ite_eq_right (by decide : (2 : Time) ≠ 0)]
    exact ordinary_sum hξ hu count_two
  · rw [ite_eq_right (by decide : (4 : Time) ≠ 0)]
    exact ordinary_sum hξ hu count_four
  · rw [ite_eq_right (by decide : (5 : Time) ≠ 0)]
    exact ordinary_sum hξ hu count_five
  · rw [ite_eq_right (by decide : (13 : Time) ≠ 0), lag_half (third_scalar hξ) hx hu,
      lag_half (third_scalar hξ) hx hv]
    norm_num
  · intro j hj
    rw [triple_lag, triple_lag]
    simpa only [triple_zero] using hj
  · intro j hj
    rw [negative_lag hx, negative_lag hx, add_comm]
    simpa only [neg_eq_zero] using hj

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre
