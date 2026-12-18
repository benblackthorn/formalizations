module

public import ConductorDescent.Further.AtFortyFour.Masks.Columns

/-!
# Linear evaluation of a coefficient column
-/

public section

namespace ConductorDescent.FortyFour

namespace Lift

open Finset Pack

/-- Reading a lane and evaluating a linear form use the same addition laws. -/
structure Reader where
  /-- The ternary value assigned to a coefficient column by this linear evaluation. -/
  val : Pack → ZMod 3
  zero : val empty = 0
  plus : ∀ x y, val (add x y) = val x + val y
  smul : ∀ a x, val (scale a x) = a * val x

namespace Reader

/-- Read a single entry of each packed column at index `i`. -/
@[expose]
def lane (i : ℕ) : Reader :=
  ⟨fun x => x.read i, read_empty i, fun _ _ => read_add _ _ i, fun _ _ => read_scale _ _ i⟩

theorem flip_val (L : Reader) (x : Pack) : L.val x.flip = -L.val x := by
  have h : x.flip = scale (-1) x := by simp +decide [scale]
  rw [h, L.smul, neg_one_mul]

theorem minus (L : Reader) (x y : Pack) : L.val (sub x y) = L.val x - L.val y := by
  rw [sub, L.plus, L.flip_val, sub_eq_add_neg]

/-- Evaluate a linear form on the first `d` entries of `u`. -/
@[expose]
def linear (d : ℕ) (u : ℕ → ZMod 3) : Reader where
  val x := ∑ i ∈ range d, x.read i * u i
  zero := by simp [read_empty]
  plus x y := by simp [read_add, add_mul, sum_add_distrib]
  smul a x := by simp [read_scale, mul_assoc, mul_sum]

theorem basis {d i : ℕ} (u : ℕ → ZMod 3) (hi : i < d) :
    (linear d u).val (point i) = u i := by
  simp [linear, read_point, ite_mul, hi]

/-- Evaluate a quadratic form on 32 coordinates with coefficient `(i,j)` stored at `32*i+j`. -/
@[expose]
def matrix (u : ℕ → ZMod 3) : Reader where
  val x := ∑ i ∈ range 32, ∑ j ∈ range 32, x.read (32*i+j) * u i * u j
  zero := by simp [read_empty]
  plus x y := by simp [read_add, add_mul, sum_add_distrib]
  smul a x := by simp [read_scale, mul_assoc, mul_sum]

end Reader

namespace Pack

/-- Add the columns at indices zero through `n−1`. -/
@[expose]
def total (f : ℕ → Pack) : ℕ → Pack
  | 0 => empty
  | n+1 => add (total f n) (f n)

theorem eval_total (L : Reader) (f : ℕ → Pack) (d : ℕ) :
    L.val (total f d) = ∑ i ∈ range d, L.val (f i) := by
  induction d with
  | zero => simp [total, L.zero]
  | succ n ih => rw [total, L.plus, ih, sum_range_succ]

/-- Combine the first `d` rows with the corresponding coefficients of `v`. -/
@[expose]
def combine (v : Pack) (rows : ℕ → Pack) (d : ℕ) : Pack :=
  total (fun i => scale (v.read i) (rows i)) d

theorem eval_combine (L : Reader) (v : Pack) (rows : ℕ → Pack) (d : ℕ) :
    L.val (combine v rows d) = (Reader.linear d (fun i => L.val (rows i))).val v := by
  simp only [combine, eval_total, L.smul, Reader.linear]

theorem combine_zero (L : Reader) (v : Pack) (rows : ℕ → Pack) (d : ℕ)
    (h : ∀ i < d, L.val (rows i) = 0) : L.val (combine v rows d) = 0 := by
  rw [eval_combine, Reader.linear]
  exact sum_eq_zero (fun i hi => mul_eq_zero_of_right _ (h _ (mem_range.mp hi)))

end Pack
end Lift

end ConductorDescent.FortyFour
