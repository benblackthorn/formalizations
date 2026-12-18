module

public import ConductorDescent.Applications.SharedProjection
public import ConductorDescent.Applications.SharedStack

/-!
# Testing every assignment to the shared signs

Start with the affine term. At each stage append copies with the
next coefficient added and subtracted. The address used by one
sign pattern is independent of the coefficients.
-/

public section

namespace ConductorDescent.SharedSigns

open DigitCheck

open SparseRows (scalar)

/-- The required sum for each assignment to the first d signs. -/
@[expose]
def grid (w : ℕ) (z : Lanes) (u : ℕ → Lanes) : ℕ → Lanes
  | 0 => z
  | d + 1 =>
    let a := grid w z u d
    let b := across w d (u d)
    splice (w * 2 ^ d) (plus a b) (diff a b)

/-- Select the permitted private sums of the required magnitude. -/
@[expose]
def permits (w d : ℕ) (P : ℕ → ℕ) (s : Lanes) : ℕ :=
  let h := fun j => copies w (P j) d
  choose s.nz (choose s.two (h 2 ||| h 3) (h 1 ||| h 4)) (h 0)

variable {d w p j : ℕ} {y : Word}

theorem grid_position (d : ℕ) (hs : ∀ i, y i = 1 ∨ y i = -1) :
    ∃ j < 2 ^ d, ∀ (w : ℕ) (z : Lanes) (u : ℕ → Lanes) (p : ℕ), p < w →
      (grid w z u d).atBit (j * w + p) = required p d z u y := by
  induction d with
  | zero =>
    exact ⟨0, by decide, fun w z u p _ => by simp [grid, required, scalar]⟩
  | succ d ih =>
    obtain ⟨j, hj, he⟩ := ih
    rw [pow_succ]
    rcases hs d with hy | hy
    · refine ⟨j, by omega, fun w z u p hp => ?_⟩
      rw [grid, at_left (field_bound hp hj), at_plus, he _ _ _ _ hp, at_across hp hj,
        required, required, scalar, scalar, Finset.sum_range_succ, hy, mul_one, add_assoc]
    refine ⟨2 ^ d + j, by omega, fun w z u p hp => ?_⟩
    rw [grid, Nat.add_mul, Nat.mul_comm (2 ^ d), Nat.add_assoc, at_right, at_diff,
      he _ _ _ _ hp, at_across hp hj, required, required, scalar, scalar,
      Finset.sum_range_succ, hy, mul_neg, mul_one, sub_eq_add_neg, add_assoc]

private theorem accepts (z b n : Bool) (f : ℕ → Bool)
    (h : f (-value z b n).val = true) :
    (if z then if b then f 2 || f 3 else f 1 || f 4 else f 0) = true := by
  cases z <;> cases b <;> cases n <;>
    simp only [Bool.false_eq_true, ite_true, ite_false, Bool.or_eq_true] <;>
    first | exact h | exact .inl h | exact .inr h

theorem permits_bit (hp : p < w) (hj : j < 2 ^ d) (P : ℕ → ℕ) (s : Lanes)
    (h : (P (-(s.atBit (j * w + p))).val).testBit p = true) :
    (permits w d P s).testBit (j * w + p) = true := by
  simp only [permits, choose_bit, copy_bit hp hj, Nat.testBit_or]
  exact accepts _ _ _ (fun i => (P i).testBit p) h

end ConductorDescent.SharedSigns
