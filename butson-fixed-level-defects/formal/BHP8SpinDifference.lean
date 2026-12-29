module

public import BHP8PeakMean

public section

/- An undivided identity at every parameter, including zero. No
   differentiation under Haar integration or division on a trace fibre. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge.Spin

/-- Sine of the plane rotation with half-angle tangent `t`. -/
@[expose] def step (t : ℝ) : ℝ := 2*t/(1+t^2)
/-- Updated one-plus-trace coordinate under a plane rotation. -/
@[expose] def nextX (t x y z : ℝ) : ℝ := x + step t * (y - t*z)
/-- Updated difference of transposed entries under the same plane rotation. -/
@[expose] def nextY (t y z : ℝ) : ℝ := y - step t * (z + t*y)

/-- Polynomial factor of `a^n-b^n` after removing `a-b`, defined also on the diagonal. -/
@[expose] def splitPow (a b : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => a^n + b * splitPow a b n

theorem split_law (a b : ℝ) (n : ℕ) :
    a^n - b^n = (a-b) * splitPow a b n := by
  induction n with
  | zero => simp [splitPow]
  | succ n ih =>
    rw [pow_succ, pow_succ, splitPow]
    calc
      _ = (a-b) * a^n + b * (a^n-b^n) := by ring
      _ = _ := by rw [ih]; ring

theorem split_diag (x : ℝ) (n : ℕ) :
    x * splitPow x x n = (n : ℝ) * x^n := by
  induction n with
  | zero => simp [splitPow]
  | succ n ih =>
    rw [splitPow, ih, Nat.cast_succ, pow_succ]
    ring

/-- Change of the mixed moment integrand `y x^n` with the sine factor removed algebraically. -/
@[expose] def diff (n : ℕ) (t x y z : ℝ) : ℝ :=
  y * (y-t*z) * splitPow (nextX t x y z) x n - (z+t*y) * (nextX t x y z)^n

theorem difference (n : ℕ) (t x y z : ℝ) :
    nextY t y z * (nextX t x y z)^n - y*x^n = step t * diff n t x y z := by
  let a := nextX t x y z
  calc
    _ = y * (a^n-x^n) - step t * (z+t*y) * a^n := by
      change nextY t y z * a^n - y*x^n = _
      unfold nextY
      ring
    _ = _ := by
      rw [split_law]
      have h : a-x = step t * (y-t*z) := by unfold a nextX; ring
      rw [h]
      unfold diff
      change _ = step t * (y * (y-t*z) * splitPow a x n - (z+t*y)*a^n)
      ring

theorem at_zero (n : ℕ) (x y z : ℝ) :
    diff n 0 x y z = y^2 * splitPow x x n - z*x^n := by
  simp [diff, nextX, step, sq]

theorem three_terms (n : ℕ) (x y₁ y₂ y₃ z₁ z₂ z₃ : ℝ)
    (hy : y₁^2 + y₂^2 + y₃^2 = (4-x)*x)
    (hz : z₁ + z₂ + z₃ = 2*(x-1)) :
    diff n 0 x y₁ z₁ + diff n 0 x y₂ z₂ + diff n 0 x y₃ z₃ =
      (4*(n:ℝ)+2) * x^n - ((n:ℝ)+2) * x^(n+1) := by
  rw [at_zero, at_zero, at_zero]
  calc
    _ = (y₁^2 + y₂^2 + y₃^2) * splitPow x x n - (z₁ + z₂ + z₃) * x^n := by ring
    _ = _ := by
      rw [hy, hz, mul_assoc (4-x) x, split_diag, pow_succ]
      ring

end Butson.EightMoment.PeakBridge.Spin
end
