module

public import ConductorDescent.Interval.TriangleLayout
public import ConductorDescent.Interval.TriangleMeasure
import ConductorDescent.Boundary.Splitting

/-!
# Evaluating a symbolic row

The phase classes are indexed by distinct cubes. Rotating the label
within a class changes its ternary exponent and preserves its cube.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary

/-- Three nonzero phase representatives with distinct cubes, starting at one. -/
@[expose]
def Palette (f : Fin 3 → ℂ) : Prop :=
  f 0 = 1 ∧ (∀ i, f i ≠ 0) ∧ Function.Injective (fun i => f i ^ 3)

/-- A letter in the class with phase f a.1. -/
@[expose]
noncomputable def value (f : Fin 3 → ℂ) (a : Symbol) : ℂ :=
  f a.1 * root 3 ^ a.2.val

theorem cubic_pow (i : Fin 3) : (root 3 ^ i.val) ^ 3 = 1 := by
  rw [pow_right_comm, (root_primitive 3 (by decide)).pow_eq_one, one_pow]

theorem value_cube (f : Fin 3 → ℂ) (a : Symbol) : value f a ^ 3 = f a.1 ^ 3 := by
  rw [value, mul_pow, cubic_pow, mul_one]

theorem same_cube {a b : ℂ} (nz : b ≠ 0) (eq : a ^ 3 = b ^ 3) :
    ∃ i : Fin 3, a = b * root 3 ^ i.val := by
  have hit := cycle_mem (by decide : Nat.Prime 3) nz eq
  unfold cycleBag rowBag at hit
  obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hit
  exact ⟨i, hi.symm⟩

private theorem cubic_add (i j : Fin 3) :
    root 3 ^ (i + j).val = root 3 ^ i.val * root 3 ^ j.val := by
  have test : ∀ a b : Fin 3, (a + b).val ≡ a.val + b.val [MOD 3] := by decide
  rw [← pow_add]
  exact pow_eq_pow_of_modEq (test i j) (root_primitive 3 (by decide)).pow_eq_one

private theorem moved (f : Fin 3 → ℂ) (a : Symbol) (d : Fin 3) :
    value f (rotate a d) = value f a * root 3 ^ d.val := by
  simp only [value, rotate, cubic_add, mul_assoc]

theorem evaluate_code {f : Fin 3 → ℂ} (h : Palette f) (i : Layout) (a b : Symbol) :
    value f ∘ code i a b = arrange i (array (value f a) (value f b)) := by
  have eq : value f ∘
      ![(0, 1), (0, 2), a, rotate a 1, rotate a 2, b, rotate b 1, rotate b 2] =
      array (value f a) (value f b) := by
    funext x
    fin_cases x
    · change f 0 * root 3 ^ 1 = root 3
      rw [h.1, one_mul, pow_one]
    · change f 0 * root 3 ^ 2 = root 3 ^ 2
      rw [h.1, one_mul]
    · rfl
    · exact (moved f a 1).trans (by rw [show (1 : Fin 3).val = 1 by rfl, pow_one]; rfl)
    · exact moved f a 2
    · rfl
    · exact (moved f b 1).trans (by rw [show (1 : Fin 3).val = 1 by rfl, pow_one]; rfl)
    · exact moved f b 2
  rw [← eq]
  rfl

/-- A directed product has the quotient of the two phases, rotated by
the difference of the two ternary exponents. -/
theorem product (f : Fin 3 → ℂ) (a b : Symbol) :
    value f a / value f b = f a.1 / f b.1 * root 3 ^ (a.2 - b.2).val := by
  have nz := pow_ne_zero b.2.val ((root_primitive 3 (by decide)).ne_zero (by decide))
  have sub : root 3 ^ a.2.val / root 3 ^ b.2.val = root 3 ^ (a.2 - b.2).val := by
    rw [div_eq_iff nz, ← cubic_add, sub_add_cancel]
  rw [value, value, mul_div_mul_comm, sub]

theorem shifted (inside : Bool) {z : ℂ} (nz : z ≠ 0) (t : Fin 3)
    {f : Fin 3 → ℂ} (a b : Symbol) (d : Fin 3)
    (eq : f a.1 / f b.1 = z * root 3 ^ d.val) :
    measure inside z t (value f a / value f b) = weight inside t (a.2 - b.2 + d) := by
  rw [product, eq, mul_assoc, mul_comm (root 3 ^ d.val), ← cubic_add, measure_at inside nz]

/-- Score any row by scoring pairs of its symbols. -/
theorem score_symbols {f : Fin 3 → ℂ} (h : Palette f) (W : Code) (inside : Bool) (z : ℂ) :
    score inside z (value f ∘ W) =
      statistic (fun t x y => measure inside z t (value f x / value f y)) W := by
  have one : value f (0, 0) = 1 := by simp [value, h.1]
  simp only [score, statistic, Function.comp_apply, one, div_one]

theorem internal_score {f : Fin 3 → ℂ} (h : Palette f) (W : Code) :
    score true 1 (value f ∘ W) = internal W := by
  have eq (t : Fin 3) (a b : Symbol) :
      measure true 1 t (value f a / value f b) =
        if a.1 = b.1 then weight true t (a.2 - b.2) else 0 := by
    split
    next e =>
      rw [product, e, div_self (h.2.1 _), measure_at true one_ne_zero]
    next ne =>
      apply measure_away
      rw [one_pow, div_pow, value_cube, value_cube]
      exact fun e => ne (h.2.2 ((div_eq_one_iff_eq (pow_ne_zero _ (h.2.1 _))).mp e))
  rw [score_symbols h]
  simp only [eq, internal]

end ConductorDescent.Interval.Triangles
