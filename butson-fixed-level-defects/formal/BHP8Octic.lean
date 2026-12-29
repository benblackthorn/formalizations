module

public import Mathlib.Analysis.Complex.Basic

public section

/- A signed integral numerator. No noncomputable field operation is
   used by the checker; evaluation appears in soundness only. -/
namespace Butson.EightMoment.Exact
open scoped ComplexConjugate

/-- Integral coefficients of a polynomial of degree below four in the primitive eighth root. -/
structure Quad where
  /-- Constant coefficient of the reduced polynomial. -/
  a : ℤ
  /-- Coefficient of the primitive eighth root. -/
  b : ℤ
  /-- Coefficient of the square of the primitive eighth root. -/
  c : ℤ
  /-- Coefficient of the cube of the primitive eighth root. -/
  d : ℤ
  deriving @[expose] DecidableEq

/-- Include an integer as a constant polynomial. -/
@[expose] def whole (n : ℤ) : Quad := ⟨n,0,0,0⟩

/-- Add two reduced eighth-root expressions coefficientwise. -/
@[expose] def plus (x y : Quad) : Quad :=
  ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩

/-- Multiply the polynomials and reduce using the fourth power relation `ζ⁴ = -1`. -/
@[expose] def times (x y : Quad) : Quad :=
  ⟨x.a*y.a - x.b*y.d - x.c*y.c - x.d*y.b,
   x.a*y.b + x.b*y.a - x.c*y.d - x.d*y.c,
   x.a*y.c + x.b*y.b + x.c*y.a - x.d*y.d,
   x.a*y.d + x.b*y.c + x.c*y.b + x.d*y.a⟩

/-- Scale all four coefficients by the same integer. -/
@[expose] def byInt (n : ℤ) (x : Quad) : Quad := ⟨n*x.a,n*x.b,n*x.c,n*x.d⟩
/-- Conjugate the eighth-root expression by sending the generator to its reciprocal. -/
@[expose] def flip (x : Quad) : Quad := ⟨x.a,-x.d,-x.c,-x.b⟩

/-- Evaluate the four coefficients in ascending powers of a complex number. -/
@[expose] noncomputable def ev (z : ℂ) (x : Quad) : ℂ :=
  (x.a : ℂ) + x.b*z + x.c*z^2 + x.d*z^3

theorem ev_whole (z : ℂ) (n : ℤ) : ev z (whole n) = (n : ℂ) := by
  simp [ev,whole]

theorem ev_plus (z : ℂ) (x y : Quad) : ev z (plus x y) = ev z x + ev z y := by
  simp only [ev,plus,Int.cast_add]
  ring

theorem ev_byInt (z : ℂ) (n : ℤ) (x : Quad) :
    ev z (byInt n x) = (n : ℂ) * ev z x := by
  simp only [ev,byInt,Int.cast_mul]
  ring

variable {z : ℂ}

theorem ev_times (h4 : z^4 = -1) (x y : Quad) :
    ev z (times x y) = ev z x * ev z y := by
  let high : ℂ := (x.b : ℂ)*y.d + (x.c : ℂ)*y.c + (x.d : ℂ)*y.b +
    z*((x.c : ℂ)*y.d + (x.d : ℂ)*y.c) + z^2*((x.d : ℂ)*y.d)
  calc
    ev z (times x y) = ev z x * ev z y - (z^4+1)*high := by
      simp only [ev,times,high,Int.cast_add,Int.cast_sub,Int.cast_mul]
      ring
    _ = _ := by rw [h4]; ring

theorem conj_first (h4 : z^4 = -1) (hu : z * conj z = 1) : conj z = -(z^3) := by
  have nz : z ≠ 0 := by
    intro e
    rw [e,zero_mul] at hu
    exact zero_ne_one hu
  apply mul_left_cancel₀ nz
  rw [hu,show z * -(z^3) = -(z^4) by ring,h4,neg_neg]

theorem ev_flip (h4 : z^4 = -1) (hu : z * conj z = 1) (x : Quad) :
    ev z (flip x) = conj (ev z x) := by
  have a := conj_first h4 hu
  have b : conj (z^2) = -(z^2) := by
    rw [map_pow,a,show (-(z^3))^2 = z^4*z^2 by ring,h4,neg_one_mul]
  have c : conj (z^3) = -z := by
    rw [map_pow,a,show (-(z^3))^3 = -(z^4*z^4*z) by ring,h4]
    ring
  simp only [ev,flip,map_add,map_mul,map_intCast,Int.cast_neg,b,c,a]
  ring

end Butson.EightMoment.Exact
