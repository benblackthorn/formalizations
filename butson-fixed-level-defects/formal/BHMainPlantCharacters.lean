module

public import BHMainPlantStep
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

noncomputable section
namespace BHMain.Plant.Fourier
open scoped ComplexConjugate

/-- A residue and a vector index one row or column. -/
abbrev Axis (m : ℕ) (D : Type) := ZMod m × Vec m D
/-- The row vector and column residue specifying a Fourier block. -/
abbrev Block (m : ℕ) (D : Type) := Vec m D × ZMod m
/-- Physical coordinates of a single matrix entry. -/
abbrev Cell (m : ℕ) (D : Type) := Axis m D × Axis m D

variable {m : ℕ} {D : Type} [Fintype D] {ζ : ℂ}

/-- Root power at the least nonnegative representative of a residue. -/
@[expose] def phase (ζ : ℂ) (a : ZMod m) : ℂ := ζ ^ a.val

/-- Coordinate pairing with values modulo `m`. -/
@[expose] def dot (x y : Vec m D) : ZMod m := ∑ i, x i * y i

/-- Entry exponent with the vector permutation chosen by the column residue. -/
@[expose] def digit (P : Family m D) (i j : Axis m D) : ZMod m :=
  i.1*j.1 + dot (P j.1 i.2) j.2

/-- Physical rows (z,s), columns (j,x). The permutation is chosen by j. -/
@[expose] def H (P : Family m D) (ζ : ℂ) : Matrix (Axis m D) (Axis m D) ℂ :=
  Matrix.of fun i j => phase ζ (digit P i j)

/-- Sum of the scalar and vector pairings on the product index set. -/
@[expose] def value (a x : Axis m D) : ZMod m := a.1*x.1 + dot a.2 x.2
/-- Product character with frequency `a`, evaluated at `x`. -/
@[expose] def char (ζ : ℂ) (a x : Axis m D) : ℂ := phase ζ (value a x)

theorem dot_swap (x y : Vec m D) : dot x y = dot y x := by
  unfold dot
  exact Finset.sum_congr rfl fun i _ => mul_comm (x i) (y i)

theorem dot_scale (w : ZMod m) (x y : Vec m D) :
    dot (scale w x) y = w * dot x y := by
  simp only [dot, scale, mul_assoc, Finset.mul_sum]

theorem dot_diff (x y z : Vec m D) :
    dot (diff x y) z = dot x z - dot y z := by
  simp only [dot, diff, sub_mul, Finset.sum_sub_distrib]

theorem dot_right (x y z : Vec m D) :
    dot x (plus y z) = dot x y + dot x z := by
  simp only [dot, plus, mul_add, Finset.sum_add_distrib]

variable [NeZero m]

omit [NeZero m] in
theorem phase_zero (ζ : ℂ) : phase ζ (0 : ZMod m) = 1 := by
  simp [phase]

theorem phase_add (hz : IsPrimitiveRoot ζ m) (a b : ZMod m) :
    phase ζ (a+b) = phase ζ a * phase ζ b := by
  unfold phase
  rw [ZMod.val_add, ← pow_add]
  let k := a.val + b.val
  calc
    _ = ζ ^ (k % m) * ζ ^ (m * (k / m)) := by
      rw [pow_mul, hz.pow_eq_one, one_pow, mul_one]
    _ = _ := by rw [← pow_add, Nat.mod_add_div]

theorem phase_unit (hz : IsPrimitiveRoot ζ m) (a : ZMod m) :
    phase ζ a * conj (phase ζ a) = 1 := by
  unfold phase
  rw [map_pow, ← mul_pow, Complex.mul_conj',
    Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (NeZero.ne m)]
  simp

theorem phase_sub (hz : IsPrimitiveRoot ζ m) (a b : ZMod m) :
    phase ζ (a-b) = phase ζ a * conj (phase ζ b) := by
  calc
    _ = phase ζ (a-b) * (phase ζ b * conj (phase ζ b)) := by
      rw [phase_unit hz, mul_one]
    _ = _ := by rw [← mul_assoc, ← phase_add hz, sub_add_cancel]

theorem phase_pow (hz : IsPrimitiveRoot ζ m) (a : ZMod m) (n : ℕ) :
    phase ζ a ^ n = phase ζ ((n : ZMod m)*a) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, phase_zero]
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, phase_add hz]

theorem phase_test (hz : IsPrimitiveRoot ζ m) (a : ZMod m) :
    phase ζ a = 1 ↔ a=0 := by
  constructor
  · intro eq
    have d := (hz.pow_eq_one_iff_dvd a.val).mp eq
    have small := ZMod.val_lt a
    have zero : a.val = 0 := by
      by_contra h
      exact (not_le_of_gt small) (Nat.le_of_dvd (Nat.pos_of_ne_zero h) d)
    have back := ZMod.natCast_zmod_val a
    rw [zero, Nat.cast_zero] at back
    exact back.symm
  · intro eq
    rw [eq, phase_zero]

theorem powered (hz : IsPrimitiveRoot ζ m) (P : Family m D) (u : (ZMod m)ˣ)
    (i j : Axis m D) :
    H P ζ i j ^ (u : ZMod m).val = phase ζ ((u : ZMod m)*digit P i j) := by
  change phase ζ (digit P i j) ^ (u : ZMod m).val = _
  rw [phase_pow hz, ZMod.natCast_zmod_val]

end BHMain.Plant.Fourier
end
