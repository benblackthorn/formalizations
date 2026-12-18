module

public import ConductorDescent.NineMotion.Middle.Tally
import ConductorDescent.NineMotion.Middle.Costs

/-!
# Strict and weak order within a block

One shift by the field width moves each following entry
alongside its predecessor. The final entry is exempt from
comparison.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Lanes

open Pentagon.Binary

variable {n w r i j k : ℕ}

theorem next_cell (w z k i : ℕ) :
    cell w (z >>> w) k i = cell w z k (i+1) := by
  rw [cell,cell,piece,piece,← Nat.shiftRight_add,Nat.add_mul,one_mul,Nat.add_comm w]

theorem room_difference (z : ℕ) (h : k < w) (strict : Bool) :
    room n w (fun i =>
      (cell w z k (i+1) : ℤ) - cell w z k i - if strict then 1 else 0) := by
  intro i _
  have he (a : ℕ) : (cell w z k a : ℤ) < 2^(w-1) := by
    have := (cell_lt w z k a).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show k ≤ w-1 by omega))
    exact_mod_cast this
  have := he i
  have := he (i+1)
  dsimp only
  split <;> omega

/-- Mark adjacent fields whose low k bits increase, allowing equality unless strict. -/
@[expose] def ascending (n w z k : ℕ) (strict : Bool) : ℕ :=
  signs (n-1) w ((cut (n-1) w (z >>> w) 0 k : ℤ) - cut (n-1) w z 0 k -
    if strict then (stripe (n-1) w : ℤ) else 0)

/-- The comparison at position r refers to entries r and r+1. -/
theorem ascending_bit (h : k < w) (z : ℕ) (s : Bool) (hr : r+1 < n) :
    (ascending n w z k s).testBit (r*w) = true ↔
      cell w z k r + (if s then 1 else 0) ≤ cell w z k (r+1) := by
  have hw : 0 < w := by omega
  have ht : (if s then (stripe (n-1) w : ℤ) else 0) =
      word (n-1) w (fun _ => if s then 1 else 0) := by
    cases s
    · simp [word]
    exact stripe_word _ hw
  simp only [ascending,ht,low_word hw _ h.le,minus,next_cell]
  rw [check_bit hw (room_difference z h s) (show r < n-1 by omega)]
  split <;> omega

theorem ordered {f : ℕ → ℕ}
    (h : ∀ r, r+1 < n → f r < f (r+1)) (hi : i < j) (hj : j < n) : f i < f j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with he|hl
    · rw [he]
      exact h _ hj
    exact (ih hl (by omega)).trans (h _ hj)

theorem strict {z : ℕ} (h : k < w)
    (hz : ascending n w z k true = stripe (n-1) w) (hi : i < j) (hj : j < n) :
    cell w z k i < cell w z k j := by
  refine ordered (fun r hr => ?_) hi hj
  have he := (ascending_bit h z true hr).mp (by rw [hz,one (by omega) (by omega)])
  exact he

end ConductorDescent.NineMotion.Middle.Lanes
