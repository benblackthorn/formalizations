module

public import ConductorDescent.Further.AtFortyFour.Lifts.Uniform

/-!
# Replacing the deviations by their squares

Every retained expression is quadratic in the means, with only
pure squares in the remaining coordinates. Their values are binary.
-/

public section

namespace ConductorDescent.FortyFour

namespace Lift.Grid

open Pack Finset

/-- Leave coordinates through `d` unchanged and replace later ternary values by their squares. -/
@[expose]
def squash (d : ℕ) (v : ℕ → ZMod 3) (i : ℕ) : ZMod 3 := if i ≤ d then v i else (v i)^2

/-- Allow products among coordinates through `d` and only diagonal squares thereafter. -/
@[expose]
def block (d : ℕ) : ℕ :=
  stack 32 (fun i => if i ≤ d then 2^(d+1)-1 else 2^i) 32

/-- The form uses later coordinates only through their individual squares. -/
@[expose]
def stable (d : ℕ) (q : Pack) : Prop := q.occupied &&& block d = q.occupied

instance (d : ℕ) (q : Pack) : Decidable (stable d q) := by unfold stable; infer_instance

theorem invariant {d : ℕ} {q : Pack} (s : stable d q) (v : ℕ → ZMod 3) :
    (Reader.matrix (squash d v)).val q = (Reader.matrix v).val q := by
  simp only [Reader.matrix]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  by_cases e : q.read (32*i+j) = 0
  · rw [e, zero_mul, zero_mul, zero_mul, zero_mul]
  rw [read_zero, ← show q.occupied &&& block d = q.occupied from s, Nat.testBit_and,
    block, stack_at _ (mem_range.mp hi) (mem_range.mp hj)] at e
  by_cases le : i ≤ d
  · have lj : j ≤ d := by
      by_contra h
      simp [le, Nat.testBit_two_pow_sub_one, show ¬j < d+1 by omega] at e
    simp only [squash, ite_eq_left le, ite_eq_left lj]
  have eq : j = i := by
    by_contra h
    simp [le, Ne.symm h] at e
  subst j
  simp only [squash, ite_eq_right le]
  exact (by decide : ∀ a b : ZMod 3, a*b^2*b^2 = a*b*b) _ _

/-- Extend the grid by the stated number of coordinates taking only zero and one. -/
@[expose]
def binary (g : Grid) : ℕ → Grid
  | 0 => g
  | n+1 => (binary g n).grow 2

@[simp]
theorem binary_count (g : Grid) (n : ℕ) : (g.binary n).count = g.count+n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [binary, grow, ih, Nat.add_assoc]

theorem extend_count (g : Grid) (n : ℕ) : (g.extend n).count = g.count+n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [extend, grow, ih, Nat.add_assoc]

/-- Enumerate `d` ternary coordinates and `b` binary coordinates after the constant one. -/
@[expose]
def trial (d b : ℕ) : Grid := (start.extend d).binary b

theorem try_all {v : ℕ → ZMod 3} (e : v 0 = 1) (d b : ℕ) :
    ∃ a, (trial d b).holds (squash d v) a := by
  induction b with
  | zero =>
    exact extend_holds (initial (v := squash d v) (by simp [squash, e])) d
  | succ n ih =>
    obtain ⟨a,h⟩ := ih
    apply grow_holds h
    have lt : d < (trial d n).count := by
      rw [trial, binary_count, extend_count]
      change d < 1 + d + n
      omega
    rw [squash, ite_eq_right (not_le_of_gt lt)]
    exact (by decide : ∀ z : ZMod 3, (z^2).val < 2) _

end Lift.Grid

end ConductorDescent.FortyFour
