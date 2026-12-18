module

public import ConductorDescent.Further.AtFortyFour.Lifts.Retain

/-!
# Testing a quadratic consequence on a partial assignment

The bit mask covers the square of the known variables. Equations
involving any other coefficient are ignored.
-/

public section

namespace ConductorDescent.FortyFour

namespace Lift.Grid

open Pack Finset

/-- Bit mask of pairs of indices below `d` in the matrix with 32 entries per row. -/
@[expose]
def zone (d : ℕ) : ℕ := stack 32 (fun _ => 2^d-1) d

private theorem bit_zone {d i j : ℕ} (hj : j < 32) :
    (zone d).testBit (32*i+j) = decide (i < d ∧ j < d) := by
  by_cases h : i < d
  · rw [zone, stack_at _ h hj, Nat.testBit_two_pow_sub_one]
    simp [h]
  rw [zone, stack_clear _ _ _ _ (by omega)]
  simp [h]

/-- Evaluate the assigned part of a quadratic form on every row of the grid at once. -/
@[expose]
def evaluate (g : Grid) (q : Pack) : Pack :=
  total (fun i => total (fun j =>
    scale (q.read (32*i+j)) (multiply (g.col i) (g.col j))) g.count) g.count

/-- All nonzero coefficients use assigned coordinates and the grid has at most 32 coordinates. -/
@[expose]
def inside (g : Grid) (q : Pack) : Prop :=
  g.count ≤ 32 ∧ q.occupied &&& zone g.count = q.occupied

instance (g : Grid) (q : Pack) : Decidable (inside g q) := by unfold inside; infer_instance

private theorem outside {g : Grid} {q : Pack} (ok : g.inside q) (i j : ℕ)
    (hj : j < 32) (h : ¬(i < g.count ∧ j < g.count)) : q.read (32*i+j) = 0 := by
  rw [read_zero, ← ok.2, Nat.testBit_and, bit_zone hj, decide_eq_false h, Bool.and_false]

private theorem restrict {m n : ℕ} (le : m ≤ n) {x y : ℕ → ZMod 3}
    (same : ∀ i ∈ range m, x i = y i) (van : ∀ i ∈ range n, i ∉ range m → y i = 0) :
    ∑ i ∈ range m, x i = ∑ i ∈ range n, y i :=
  (sum_congr rfl same).trans (sum_subset (range_mono le) van)

theorem eval_read {g : Grid} {v : ℕ → ZMod 3} {a : ℕ} (h : g.holds v a)
    {q : Pack} (ok : g.inside q) :
    (g.evaluate q).read a = (Reader.matrix v).val q := by
  have read (f : ℕ → Pack) (d : ℕ) :
      (total f d).read a = ∑ i ∈ range d, (f i).read a := eval_total (Reader.lane a) _ _
  simp only [evaluate, read, Reader.matrix]
  apply restrict ok.1
  · intro i hi
    apply restrict ok.1
    · intro j hj
      rw [read_scale, read_multiply, h.2 i (mem_range.mp hi), h.2 j (mem_range.mp hj), mul_assoc]
    intro j hj out
    rw [outside ok i j (mem_range.mp hj) (fun e => out (mem_range.mpr e.2)), zero_mul, zero_mul]
  intro i _ out
  apply sum_eq_zero
  intro j hj
  rw [outside ok i j (mem_range.mp hj) (fun e => out (mem_range.mpr e.1)), zero_mul, zero_mul]

/-- Mark rows where the form is nonzero, ignoring a form unless all its variables are assigned. -/
@[expose]
def rejects (g : Grid) (q : Pack) : ℕ :=
  if g.inside q then (g.evaluate q).occupied else 0

theorem clear {g : Grid} {v : ℕ → ZMod 3} {a : ℕ} (h : g.holds v a)
    {q : Pack} (eq : (Reader.matrix v).val q = 0) : (g.rejects q).testBit a = false := by
  unfold rejects
  split
  · next hi => exact (read_zero _ _).mp ((eval_read h hi).trans eq)
  simp

end Lift.Grid

end ConductorDescent.FortyFour
