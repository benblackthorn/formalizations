module

public import BHSeedQuadratics

public section
noncomputable section

namespace BHRamification.Eighth

open BHPrintedPair.P8 (positive)
open scoped ComplexConjugate

theorem val_norm {d : Dig} {u v : ℤ} (eq : times (bar d) d = (u,v,0,-v)) :
    ‖val d‖ ^ 2 = u + v * Real.sqrt 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← Complex.conj_mul', ← val_bar, ← val_times, eq, combine]
  push_cast
  rfl

/-- The nine coefficients used on a side of the reconstruction. -/
structure Data where
  /-- Sum of the three roots. -/
  sum : Dig
  /-- Product of the three roots. -/
  u : Dig
  /-- Linear numerator coefficient. -/
  a : Dig
  /-- Quadratic numerator coefficient. -/
  b : Dig
  /-- Cubic numerator coefficient. -/
  c : Dig
  /-- Constant denominator coefficient. -/
  p : Dig
  /-- Linear denominator coefficient. -/
  q : Dig
  /-- Quadratic denominator coefficient. -/
  r : Dig
  /-- Cubic denominator coefficient. -/
  d : Dig

/-- Identification with the coefficients in the parent equations. -/
@[expose] def Encodes (z : Quad) (w : ℂ) (e : Data) : Prop :=
  s z = val e.sum ∧ w = val e.u ∧ a1 z = val e.a ∧ a2 z = val e.b ∧ a3 z = val e.c ∧
    b0 z = val e.p ∧ b1 z = val e.q ∧ b2 z = val e.r ∧ b3 z = val e.d

/-- Numerator and denominator evaluation in the eighth-root basis. -/
@[expose] def numerator (e : Data) (x : Dig) : Dig :=
  plus (plus (times e.a x) (times e.b (times x x))) (times e.c (times (times x x) x))

/-- Denominator before any cancellation. -/
@[expose] def denominator (e : Data) (x : Dig) : Dig :=
  plus (plus (plus e.p (times e.q x)) (times e.r (times x x))) (times e.d (times (times x x) x))

theorem sideAt {z : Quad} {w j k : ℂ} {e : Data} {x y : Dig} {u v : ℤ}
    (he : Encodes z w e) (hx : j = val x) (hy : k = val y)
    (r : plus (plus (plus (times (times x x) x) (-times e.sum (times x x)))
      (times (times e.u (bar e.sum)) x)) (-e.u) = 0)
    (m : -(numerator e x) = times y (denominator e x))
    (n : times (bar (denominator e x)) (denominator e x) = (u,v,0,-v))
    (f : u ^ 2 - 2 * v ^ 2 ≠ 0) :
    cubic z w j = 0 ∧ den z j ≠ 0 ∧ ‖den z j‖ ^ 2 = u + v * Real.sqrt 2 ∧ mate z j = k := by
  obtain ⟨s', w', a, b, c, p, q, g, d⟩ := he
  have hd : den z j = val (denominator e x) := by
    rw [den, p, q, g, d, hx]
    simp only [denominator, val_plus, val_times, pow_two, pow_succ _ 2]
  have hn : num z j = val (numerator e x) := by
    rw [num, a, b, c, hx]
    simp only [numerator, val_plus, val_times, pow_two, pow_succ _ 2]
  have nz : den z j ≠ 0 := by
    rw [hd]
    intro zero
    have t := congrArg val n
    rw [val_times, zero, mul_zero, combine] at t
    exact quad_nonzero u v f t.symm
  refine ⟨?_, nz, hd.symm ▸ val_norm n, ?_⟩
  · rw [cubic, s', w', hx]
    simpa only [val_plus, val_neg, val_times, pow_two, pow_succ _ 2, val_bar,
      val_zero, sub_eq_add_neg]
      using congrArg val r
  · rw [mate, div_eq_iff nz, hn, hd, hy, ← val_neg, ← val_times, m]

end BHRamification.Eighth
end
