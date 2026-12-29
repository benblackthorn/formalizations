module

public import BHP9FreshRoot
public import Mathlib.Algebra.BigOperators.Fin

public section

namespace BHP9.Fresh
open scoped ComplexConjugate

/-- Integral coefficients in the power basis up to degree three of a primitive twelfth root. -/
structure Co where
  /-- Constant coefficient in the reduced twelfth-root polynomial. -/
  a : ℤ
  /-- Coefficient of the primitive twelfth root. -/
  b : ℤ
  /-- Coefficient of the square of the primitive twelfth root. -/
  c : ℤ
  /-- Coefficient of the cube of the primitive twelfth root. -/
  d : ℤ
  deriving @[expose] DecidableEq

namespace Co

/-- Include an integer as a constant twelfth-root polynomial. -/
@[expose] def int (n : ℤ) : Co := ⟨n,0,0,0⟩
/-- Add two twelfth-root expressions by adding matching powers. -/
@[expose] def plus (x y : Co) : Co := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
/-- Scale each coefficient by the same signed integer. -/
@[expose] def times (n : ℤ) (x : Co) : Co := ⟨n*x.a,n*x.b,n*x.c,n*x.d⟩
/-- Multiply by the primitive root and reduce using `ζ⁴ = ζ²-1`. -/
@[expose] def rot (x : Co) : Co := ⟨-x.d,x.a,x.b+x.d,x.c⟩
/-- Conjugate the expression by replacing the twelfth root with its reciprocal. -/
@[expose] def adj (x : Co) : Co := ⟨x.a+x.c,x.b,-x.c,-x.b-x.d⟩
/-- Polynomial multiplication reduced by the twelfth cyclotomic relation. -/
@[expose] def mul (x y : Co) : Co :=
  plus (times y.a x) (plus (times y.b (rot x))
    (plus (times y.c (rot (rot x))) (times y.d (rot (rot (rot x))))))

/-- Reduced coefficients of a root power indexed modulo twelve. -/
@[expose] def atom (n : ℕ) : Co :=
  match n % 12 with
  | 0 => ⟨1,0,0,0⟩
  | 1 => ⟨0,1,0,0⟩
  | 2 => ⟨0,0,1,0⟩
  | 3 => ⟨0,0,0,1⟩
  | 4 => ⟨-1,0,1,0⟩
  | 5 => ⟨0,-1,0,1⟩
  | 6 => ⟨-1,0,0,0⟩
  | 7 => ⟨0,-1,0,0⟩
  | 8 => ⟨0,0,-1,0⟩
  | 9 => ⟨0,0,0,-1⟩
  | 10 => ⟨1,0,-1,0⟩
  | _ => ⟨0,1,0,-1⟩

/-- Evaluate the four coefficients at the chosen complex root. -/
@[expose] noncomputable def ev (x : Co) : ℂ :=
  (x.a : ℂ) + x.b*z + x.c*z^2 + x.d*z^3

theorem ev_int (n : ℤ) : ev (int n) = (n : ℂ) := by simp [ev, int]

theorem ev_plus (x y : Co) : ev (plus x y) = ev x + ev y := by
  simp only [ev, plus, Int.cast_add]
  ring

theorem ev_times (n : ℤ) (x : Co) : ev (times n x) = (n : ℂ) * ev x := by
  simp only [ev, times, Int.cast_mul]
  ring

theorem ev_rot (x : Co) : ev (rot x) = ev x * z := by
  unfold ev rot
  simp only [Int.cast_neg, Int.cast_add]
  calc
    _ = (x.a : ℂ)*z + x.b*z^2 + x.c*z^3 + x.d*(z^2-1) := by ring
    _ = _ := by rw [← z_four]; ring

theorem ev_mul (x y : Co) : ev (mul x y) = ev x * ev y := by
  simp only [mul, ev_plus, ev_times, ev_rot]
  unfold ev
  ring

theorem ev_adj (x : Co) : ev (adj x) = conj (ev x) := by
  have c2 : conj (z^2) = 1-z^2 := by
    rw [map_pow, z_conj]
    calc
      _ = z^2-2*z^4+z^6 := by ring
      _ = _ := by rw [z_four, z_six]; ring
  have c3 : conj (z^3) = -(z^3) := by rw [z_three, Complex.conj_I]
  unfold ev adj
  simp only [map_add, map_mul, map_intCast, c2, c3, z_conj]
  simp only [Int.cast_neg, Int.cast_add, Int.cast_sub]
  ring

private theorem atom_step (n : ℕ) : atom (n+1) = rot (atom n) := by
  have test : ∀ k : Fin 12, atom (k.val+1) = rot (atom k.val) := by decide
  have h := test ⟨n%12, Nat.mod_lt n (by decide)⟩
  change atom (n%12+1) = rot (atom (n%12)) at h
  unfold atom at h ⊢
  simpa only [Nat.mod_add_mod, Nat.mod_mod] using h

theorem ev_atom (n : ℕ) : ev (atom n) = z^n := by
  induction n with
  | zero =>
    change ev (int 1) = z^0
    simp only [ev_int, Int.cast_one, pow_zero]
  | succ n ih => rw [atom_step, ev_rot, ih, pow_succ]

/-- Sum six coefficient vectors along a seed row or column. -/
@[expose] def addSix (f : Site → Co) : Co :=
  plus (f 0) (plus (f 1) (plus (f 2) (plus (f 3) (plus (f 4) (f 5)))))

theorem ev_addSix (f : Site → Co) : ev (addSix f) = ∑ i, ev (f i) := by
  simp only [addSix, ev_plus]
  simp [Site, Fin.sum_univ_succ]

end Co
end BHP9.Fresh
