module

public import BHP8TurnNearest
public import BHP8ExactAngles
public import Mathlib.Analysis.Complex.Basic

public section

/- A positive return is necessary for two distinct powers to coincide.
   The orbit and all products retain the actual (real,imaginary) coordinates. -/
noncomputable section
namespace Butson.EightMoment.Rotation.Circles.Turn

/-- Complex number represented by the planar coordinate pair. -/
@[expose] def value (x : P) := phase x.1 x.2
/-- Successive nonnegative powers of a planar point, beginning with the identity. -/
@[expose] def orbit (x : P) : ℕ → P
  | 0 => (1,0)
  | n+1 => times (orbit x n) x

theorem value_times (x y : P) : value (times x y) = value x * value y := by
  calc
    _ = (x.1:ℂ)*y.1 + (x.2:ℂ)*y.2*(Complex.I*Complex.I) +
        ((x.2:ℂ)*y.1+(x.1:ℂ)*y.2)*Complex.I := by
      rw [Complex.I_mul_I]
      simp only [value,phase,times,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul]
      ring
    _ = _ := by unfold value phase; ring

theorem value_orbit (x : P) (n : ℕ) : value (orbit x n) = value x ^ n := by
  induction n with
  | zero => simp [value,phase,orbit]
  | succ n ih => rw [orbit,value_times,ih,pow_succ]

theorem stays {x : P} (h : On x) (n : ℕ) : On (orbit x n) := by
  induction n with
  | zero => simp [orbit,On]
  | succ n ih => exact plus ih h

theorem stays_in {x : P} {S : Set P} (g : System S) (h : x ∈ S) (n : ℕ) :
    orbit x n ∈ S := by
  induction n with
  | zero => exact g.one
  | succ n ih => exact g.compose _ ih _ h

theorem separate {x : P} (h : On x) (infinite : ∀ n : ℕ, value x ^ (n+1) ≠ 1)
    {i j : ℕ} (lt : i < j) : orbit x i ≠ orbit x j := by
  intro eq
  have same := congrArg value eq
  let k := j-(i+1)
  have hj : j = i+(k+1) := by unfold k; omega
  rw [value_orbit,value_orbit,hj,pow_add] at same
  have ne : value x ≠ 0 := (phase_read h).1
  apply infinite k
  apply mul_left_cancel₀ (pow_ne_zero i ne)
  rw [mul_one]
  exact same.symm

end Butson.EightMoment.Rotation.Circles.Turn
