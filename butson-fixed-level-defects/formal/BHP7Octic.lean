module

public import BHP7DigitReadout

public section

/-! Four signed integral slots, in order 1, z, z², z³. Only forward
evaluation is needed: checked equalities specialize at the same root. -/

namespace Butson.EightGap.Spin

/-- Integral coefficients in the power basis modulo `X⁴ + 1`. -/
structure Octic where
  /-- Constant coefficient in the eighth-root power basis. -/
  n0 : ℤ
  /-- Coefficient of the first power of the eighth root. -/
  n1 : ℤ
  /-- Coefficient of the square of the eighth root. -/
  n2 : ℤ
  /-- Coefficient of the cube of the eighth root. -/
  n3 : ℤ
  deriving @[expose] DecidableEq

namespace Octic

/-- Embed an integer as a constant in the four-coordinate representation. -/
@[expose] def integer (n : ℤ) : Octic := ⟨n, 0, 0, 0⟩

/-- Add coefficients in the eighth-root power basis. -/
@[expose] def add (x y : Octic) : Octic :=
  ⟨x.n0 + y.n0, x.n1 + y.n1, x.n2 + y.n2, x.n3 + y.n3⟩

/-- Multiply and reduce fourth powers by the relation `X⁴ = -1`. -/
@[expose] def mul (x y : Octic) : Octic :=
  ⟨x.n0*y.n0 - (x.n1*y.n3 + x.n2*y.n2 + x.n3*y.n1),
   x.n0*y.n1 + x.n1*y.n0 - (x.n2*y.n3 + x.n3*y.n2),
   x.n0*y.n2 + x.n1*y.n1 + x.n2*y.n0 - x.n3*y.n3,
   x.n0*y.n3 + x.n1*y.n2 + x.n2*y.n1 + x.n3*y.n0⟩

/-- Reduced coefficients of the specified nonnegative power of the generator. -/
@[expose] def monomial : ℕ → Octic
  | 0 => integer 1
  | n + 1 => mul (monomial n) ⟨0, 1, 0, 0⟩

variable {K : Type*} [CommRing K]

/-- Evaluate the four integral coefficients at `z`. -/
@[expose] def eval (z : K) (x : Octic) : K :=
  (x.n0 : K) + (x.n1 : K)*z + (x.n2 : K)*z^2 + (x.n3 : K)*z^3

theorem eval_integer (z : K) (n : ℤ) : eval z (integer n) = (n : K) := by
  simp [eval, integer]

theorem eval_add (z : K) (x y : Octic) :
    eval z (add x y) = eval z x + eval z y := by
  simp only [eval, add, Int.cast_add]
  ring

theorem eval_mul {z : K} (hz : z^4 = -1) (x y : Octic) :
    eval z (mul x y) = eval z x * eval z y := by
  have expanded : eval z x * eval z y = eval z (mul x y) + (z^4 + 1) *
      ((x.n1 : K)*(y.n3 : K) + (x.n2 : K)*(y.n2 : K) + (x.n3 : K)*(y.n1 : K) +
        ((x.n2 : K)*(y.n3 : K) + (x.n3 : K)*(y.n2 : K))*z + (x.n3 : K)*(y.n3 : K)*z^2) := by
    simp only [eval, mul, Int.cast_sub, Int.cast_add, Int.cast_mul]
    ring
  rw [expanded, hz, neg_add_cancel, zero_mul, add_zero]

theorem eval_monomial {z : K} (hz : z^4 = -1) (n : ℕ) :
    eval z (monomial n) = z^n := by
  induction n with
  | zero => rw [monomial, eval_integer, Int.cast_one, pow_zero]
  | succ n ih =>
    rw [monomial, eval_mul hz, ih, pow_succ]
    simp [eval]

theorem fourth {L : Type*} [Field L] {z : L} (hz : IsPrimitiveRoot z 8) :
    z^4 = -1 := by
  have h : (z^4 - 1) * (z^4 + 1) = 0 := by
    calc
      _ = z^8 - 1 := by ring
      _ = 0 := by rw [hz.pow_eq_one, sub_self]
  have ne : z^4 - 1 ≠ 0 := fun e =>
    (by decide : ¬ 8 ∣ 4) ((hz.pow_eq_one_iff_dvd 4).mp (sub_eq_zero.mp e))
  have h' := (mul_eq_zero.mp h).resolve_left ne
  calc
    z^4 = z^4 + 1 - 1 := by ring
    _ = -1 := by rw [h', zero_sub]

theorem atom_fourth {z : ℂ} (hz : IsPrimitiveRoot z 8) :
    atom z ^ 4 = -1 := by
  have e : incl z (atom z ^ 4) = incl z (-1) := by
    rw [map_pow, base, fourth hz, map_neg, map_one]
  exact Subtype.ext e

/-- Integer weight correcting the diagonal for the chosen sign of the mode. -/
@[expose] def signed (b : Bool) (p q : Cell) : ℤ :=
  if q = p then 1 - 6 * (if b then 1 else -1) else 1

/-- Exact eighth-root coefficient of the scaled signed system. -/
@[expose] def entry (A : Digits.Table) (b : Bool) (p q : Cell) : Octic :=
  mul (monomial (Digits.digit A p q).val) (integer (signed b p q))

theorem eval_entry {z : ℂ} (hz : IsPrimitiveRoot z 8)
    (A : Digits.Table) (b : Bool) (p q : Cell) :
    eval (atom z) (entry A b p q) = Digits.singleRows A z b p q := by
  rw [entry, eval_mul (atom_fourth hz), eval_monomial (atom_fourth hz), eval_integer]
  change _ = atom z ^ (Digits.digit A p q).val * weight (Exact z) b p q
  by_cases h : q = p <;> cases b <;> norm_num [signed, weight, sign, h]

end Octic
end Butson.EightGap.Spin
