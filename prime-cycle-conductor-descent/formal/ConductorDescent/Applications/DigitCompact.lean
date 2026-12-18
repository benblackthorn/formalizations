module

public import ConductorDescent.Applications.DigitSplice
public import ConductorDescent.Applications.DigitTriangle
public import ConductorDescent.Applications.DigitOuter

/-!
# Reading a quadratic as a linear form on products

Combine each pair of off-diagonal entries, leaving the diagonal
untouched. The coefficient at triangular index (i,j) now acts
on exactly one product of coordinates.
-/

public section

namespace ConductorDescent.DigitCheck

/-- The new row on adjoining coordinate i. -/
@[expose]
def border (w d : ℕ) (x : Lanes) (i : ℕ) : Lanes :=
  collect w (fun j =>
    let a := get w (i * d + j) x
    if i = j then a else plus a (get w (j * d + i) x)) (i + 1)

/-- Compress the initial square into a triangular array. -/
@[expose]
def compact (w d : ℕ) (x : Lanes) : ℕ → Lanes
  | 0 => blank
  | i + 1 => splice (w * triangle i) (compact w d x i) (border w d x i)

variable {w p d n : ℕ} {y z : Word}

private theorem row_border (h : Products d z y) (hp : p < w) (hn : n < d) (x : Lanes) :
    score w p (n + 1) (border w d x n) (fun j => z (triangle n + j)) =
      (∑ i ∈ Finset.range n, coeff w p (i * d + n) x * y i * y n) +
      ∑ j ∈ Finset.range (n + 1), coeff w p (n * d + j) x * y n * y j := by
  rw [score, Finset.sum_range_succ, Finset.sum_range_succ (f := fun j =>
    coeff w p (n * d + j) x * y n * y j), ← add_assoc, ← Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hh := Finset.mem_range.mp hi
    rw [border, coeff_collect hp (Nat.lt_succ_of_lt hh)]
    dsimp only
    rw [ite_eq_right hh.ne', at_plus, at_get, at_get, h n hn i hh.le, add_mul]
    ac_rfl
  rw [border, coeff_collect hp (Nat.lt_succ_self _)]
  dsimp only
  rw [ite_eq_left rfl, at_get, h n hn n le_rfl, mul_assoc]

private theorem block (h : Products d z y) (hp : p < w) (hn : n ≤ d) (x : Lanes) :
    score w p (triangle n) (compact w d x n) z =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, coeff w p (i * d + j) x * y i * y j := by
  induction n with
  | zero => simp [triangle, score]
  | succ n ih =>
    rw [triangle, compact, score_splice hp, ih (by omega), row_border h hp hn]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ rfl
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_range_succ]

theorem compact_form (h : Products d z y) (hp : p < w) (x : Lanes) :
    score w p (triangle d) (compact w d x d) z = form w p d x y :=
  block h hp le_rfl x

end ConductorDescent.DigitCheck
