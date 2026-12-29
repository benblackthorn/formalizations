module

public import RFT31T39WordTables
public import RFT31RatioStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit T39Channels

variable {ω u ξ : ℂ} {d : Bool} {w P : Time → ℂ}

/-- Difference of even and odd coefficients for the first word. -/
abbrev delta (i : R) : ℤ × ℤ := (evenLag false i - oddReal false i,-oddImag false i)

theorem minusRead (hu : IsPrimitiveRoot u 3) (i : R) :
    ((delta i).1 : ℂ) + ((delta i).2 : ℂ)*u = T39Six.oddTarget u i := by
  refine allR (q := fun j =>
    ((delta j).1 : ℂ) + ((delta j).2 : ℂ)*u = T39Six.oddTarget u j)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i
  · rw [show delta 0 = (24,0) by decide,
      show T39Six.oddTarget u 0 = 24 by rfl]
    norm_num
  · rw [show delta 1 = (0,3) by decide,
      show T39Six.oddTarget u 1 = 3*u by rfl]
    norm_num
  · rw [show delta 2 = (0,0) by decide,
      show T39Six.oddTarget u 2 = 0 by rfl]
    norm_num
  · rw [show delta 3 = (-3,0) by decide,
      show T39Six.oddTarget u 3 = -3 by rfl]
    norm_num
  · rw [show delta 4 = (-3,0) by decide,
      show T39Six.oddTarget u 4 = -3 by rfl]
    norm_num
  · rw [show delta 5 = (3,0) by decide,
      show T39Six.oddTarget u 5 = 3 by rfl]
    norm_num
  · rw [show delta 6 = (6,0) by decide,
      show T39Six.oddTarget u 6 = 6 by rfl]
    norm_num
  · rw [show delta 7 = (6,0) by decide,
      show T39Six.oddTarget u 7 = 6 by rfl]
    norm_num
  · rw [show delta 8 = (3,0) by decide,
      show T39Six.oddTarget u 8 = 3 by rfl]
    norm_num
  · rw [show delta 9 = (-3,0) by decide,
      show T39Six.oddTarget u 9 = -3 by rfl]
    norm_num
  · rw [show delta 10 = (-3,0) by decide,
      show T39Six.oddTarget u 10 = -3 by rfl]
    norm_num
  · rw [show delta 11 = (0,0) by decide,
      show T39Six.oddTarget u 11 = 0 by rfl]
    norm_num
  · rw [show delta 12 = (-3,-3) by decide,
      show T39Six.oddTarget u 12 = 3*u^2 by rfl]
    norm_num
    linear_combination -3 * (quadratic hu)

theorem actualA (hu : IsPrimitiveRoot u 3) (ω : ℂ) :
    T39Ratio.calibrated u ω (read (forward ω) (period (source false u))) := by
  refine ⟨period (source false u),rfl,?_⟩
  intro i
  have hp := measured hu false
  rw [hp.1,hp.2,← minusRead hu]
  simp only [Int.cast_sub,Int.cast_neg]
  ring

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Word
