module

public import ConductorDescent.Applications.DigitJoin
import ConductorDescent.Applications.DigitTimes

/-!
# The five site equations

The pivot is fixed to zero. In each physical row the sum of
all digits vanishes, as does the sum on the moving mask.
-/

public section

namespace ConductorDescent.DigitCheck

open Motion

/-- Pivot, two full rows and two moving rows, in that order. -/
@[expose]
def siteRow (B : Batch) (r : ℕ) : Lanes :=
  let empty := fun _ : ℕ => blank
  let full := fun _ : ℕ => mark (mask B.width)
  let make := pair B.width
  match r with
  | 0 => make (fun j => mark (fixed B j)) empty
  | 1 => make full empty
  | 2 => make empty full
  | 3 => make (fun j => mark (moving B false j)) empty
  | _ => make empty (fun j => mark (moving B true j))

variable {B : Batch} {p : ℕ} {u v : ResidueWord}

private theorem full_score {w : ℕ} (hp : p < w) (u : ResidueWord) :
    rowScore p (fun _ => mark (mask w)) u = ∑ i, u i := by
  simp only [rowScore, at_mark, mask_bit hp, ite_true, one_mul, time_sum]

private theorem pivot_score (hp : p < B.width) (hn : B.row p < 327) (u : ResidueWord) :
    rowScore p (fun j => mark (fixed B j)) u = u (time (anchor (B.row p))) := by
  simp only [rowScore, at_mark, fixed, bits_at hp, decide_eq_true_iff, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, ite_eq_left (anchor_site hn).1]

private theorem moving_score (hp : p < B.width) (u : ResidueWord) (b : Bool) :
    rowScore p (fun j => mark (moving B b j)) u =
      movingMoment (height (B.row p) (B.code p) b) u 1 := by
  rw [movingMoment, ← time_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [at_mark, moving_bit hp (Finset.mem_range.mp hi), pow_one, ite_mul, one_mul, zero_mul]
  exact ite_not _ _ _

theorem Solution.site (h : Solution (B.row p) (B.code p) u v)
    (hp : p < B.width) (hn : B.row p < 327) {r : ℕ} (hr : r < 5) :
    score B.width p 58 (siteRow B r) (join u v) = 0 := by
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with
    rfl | rfl | rfl | rfl | rfl <;>
    simp only [siteRow, score_pair hp, pivot_score hp hn, row_blank, full_score hp,
      moving_score hp, add_zero, zero_add]
  · exact h.pivot
  · simpa only [pow_one] using h.linear.first
  · simpa only [pow_one] using h.linear.second
  · exact h.linear.firstMoving
  exact h.linear.secondMoving

end ConductorDescent.DigitCheck
