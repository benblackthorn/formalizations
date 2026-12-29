module

public import RFT31ChannelsStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Channels

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit

variable {ω u : ℂ} {w P : Time → ℂ} {T : Finset Time} {n : ℕ}
  {z i : R} {d b c : Bool}

theorem quadratic (hu : IsPrimitiveRoot u 3) : u^2 + u + 1 = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr (hu.ne_one (by decide)))
  linear_combination hu.pow_eq_one

theorem independent (hu : IsPrimitiveRoot u 3) {a b : ℤ}
    (h : (a : ℂ) + (b : ℂ)*u = 0) : a = 0 ∧ b = 0 := by
  have hq : (a : ℂ)^2 - (a : ℂ)*(b : ℂ) + (b : ℂ)^2 = 0 := by
    linear_combination ((a : ℂ) - b - b*u)*h + (b : ℂ)^2*(quadratic hu)
  have hz : a^2 - a*b + b^2 = 0 := by exact_mod_cast hq
  have h₂ : b^2 = 0 := by
    nlinarith only [hz,sq_nonneg (2*a-b),sq_nonneg b]
  have hb := sq_eq_zero_iff.mp h₂
  rw [hb,mul_zero,sub_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero] at hz
  exact ⟨sq_eq_zero_iff.mp hz,hb⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Channels
