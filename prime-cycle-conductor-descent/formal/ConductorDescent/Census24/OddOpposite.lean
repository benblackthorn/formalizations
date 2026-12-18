module

public import ConductorDescent.Census24.OddParity

/-!
# The parity norm identity

Sum the pooled equations over the twelve odd lags. Their edges
join opposite columns. Replacing the even histogram by the
completed histogram minus the odd one and the mark leaves just
one autocorrelation on the odd column.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity

variable {q : ℕ} [NeZero q] {u v : Word q}

/-- Autocorrelation of the odd histogram. -/
@[expose]
def overlap (u : Word q) (d : Digit q) := ∑ a, half u a * half u (a-d)

/-- Twice the autocorrelation with the two contributions from the mark. -/
@[expose]
def norm (u : Word q) (d : Digit q) := half u d + half u (-d) + 2*overlap u d

private theorem step (u : Word q) (d : Digit q) :
    (∑ a, half u a * fixed u (a-d)) =
    (∑ a, half u a * columns 2 u 0 (a-d)) + overlap u d + half u d := by
  simp only [fixed, ← total, mul_add, sum_add_distrib, overlap]
  simp [mark, sub_eq_zero]

private theorem rev (u : Word q) (d : Digit q) :
    overlap u (-d) = overlap u d := by
  rw [overlap, overlap, ← Equiv.sum_comp (Equiv.addRight d)
    (fun a => half u a * half u (a-d))]
  simp only [sub_neg_eq_add, Equiv.coe_addRight, add_sub_cancel_right, mul_comm]

private theorem edge_odd (u : Word q) (d : Digit q) :
    edge (columns 2 u) 1 d =
      (∑ a, half u a * columns 2 u 0 (a-d)) +
      (∑ a, half u a * columns 2 u 0 (a- -d)) := by
  have he : (univ : Finset (ZMod 2)) = {1,0} := by decide
  rw [edge, he, sum_pair (by decide), sub_self, show (0 : ZMod 2)-1 = 1 by decide]
  refine congrArg (_ + ·) ?_
  rw [← Equiv.sum_comp (Equiv.addRight d)
    (fun a => columns 2 u 0 a * columns 2 u 1 (a-d))]
  simp only [Equiv.coe_addRight, sub_neg_eq_add, add_sub_cancel_right, half, mul_comm]

private theorem decompose (u : Word q) (d : Digit q) :
    edge (columns 2 u) 1 d + norm u d =
      (∑ a, half u a * fixed u (a-d)) + (∑ a, half u a * fixed u (a- -d)) := by
  rw [step, step, edge_odd, rev, norm]
  omega

private theorem invariant (hu : Complete u) (d e : Digit q) (he : 5*d = 5*e) :
    edge (columns 2 u) 1 d + norm u d = edge (columns 2 u) 1 e + norm u e := by
  rw [decompose, decompose]
  have ht (x y : Digit q) (h : 5*x = 5*y) (a : Digit q) :
      fixed u (a-x) = fixed u (a-y) := hu _ _ (by rw [mul_sub, mul_sub, h])
  simp only [ht d e he, ht (-d) (-e) (by rw [mul_neg, mul_neg, he])]

private theorem odd_sum (u : Word q) (d : Digit q) :
    (∑ t : ZMod 24, if (t.val : ZMod 2) = 1 then fixed (differences u t) d else 0) =
      edge (columns 2 u) 1 d + 12*mark d := by
  have hh : (∑ t : ZMod 24, if (t.val : ZMod 2) = 1 then 1 else 0 : ℕ) = 12 := by decide
  rw [← hh, edge_columns (by decide), sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp only [one_mul, zero_mul, add_zero]
  rfl

private theorem odd_lags (h : Pooled u v) (d e : Digit q) (he : 5*d = 5*e) :
    edge (columns 2 u) 1 d + 12*mark d + (edge (columns 2 v) 1 d + 12*mark d) =
    edge (columns 2 u) 1 e + 12*mark e + (edge (columns 2 v) 1 e + 12*mark e) := by
  rw [← odd_sum, ← odd_sum, ← odd_sum, ← odd_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split
  · rename_i hi
    have hn : i ≠ 0 := by rintro rfl; revert hi; decide
    exact pooled_iff.mp h _ hn _ _ he
  rfl

theorem norm_pair (hu : Complete u) (hv : Complete v) (h : Pooled u v)
    (d e : Digit q) (he : 5*d = 5*e) :
    norm u d + norm v d + 24*mark e = norm u e + norm v e + 24*mark d := by
  have ha := invariant hu d e he
  have hb := invariant hv d e he
  have ht := odd_lags h d e he
  omega

end Parity

end ConductorDescent.Census24.OddLabels
