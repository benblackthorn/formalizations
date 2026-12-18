module

public import ConductorDescent.Applications.SoloChoices

/-!
# Numbering the remaining sites

The running count at a selected site is its index. Reading
the sites back in this order reindexes a restricted sum.
-/

public section

namespace ConductorDescent.Solo

open Motion Refinement DigitCheck

/-- Site with the given running index, or zero outside the list. -/
@[expose]
def pos (M : ℕ → Bool) (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if M i && count M i == j then i else pos M j i

/-- Complement of a selection. -/
@[expose]
def other (M : ℕ → Bool) (i : ℕ) : Bool := !(M i)

variable {n i j : ℕ} {M : ℕ → Bool}

theorem count_other (M : ℕ → Bool) (n : ℕ) : count (other M) n = n - count M n := by
  have h (d : ℕ) : count (other M) d + count M d = d := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [count, count, other]
      cases M d <;> simp <;> omega
  have := h n
  omega

private theorem same_pos (hj : j < count M n) : pos M j (n + 1) = pos M j n := by
  rw [pos]
  simp [hj.ne']

theorem site_lt (hj : j < count M n) : pos M j n < n := by
  induction n with
  | zero => simp [count] at hj
  | succ n ih =>
    rw [pos]
    split
    · exact Nat.lt_succ_self _
    rename_i he
    rw [count] at hj
    apply Nat.lt_succ_of_lt
    apply ih
    cases h : M n <;> simp [h] at he hj <;> omega

theorem pos_count (hi : i < n) (hm : M i = true) : pos M (count M i) n = i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hl | rfl
    · rw [same_pos (index_lt hl hm), ih hl]
    simp [pos, hm]

theorem selected_sum (M : ℕ → Bool) (n : ℕ) (f : Word) :
    (∑ i ∈ Finset.range n, if M i then f i else 0) =
      ∑ j ∈ Finset.range (count M n), f (pos M j n) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have h : ∑ j ∈ Finset.range (count M n), f (pos M j (n + 1)) =
        ∑ j ∈ Finset.range (count M n), f (pos M j n) :=
      Finset.sum_congr rfl fun j hj => congrArg f (same_pos (Finset.mem_range.mp hj))
    rw [Finset.sum_range_succ, ih, count]
    cases hx : M n
    · simpa using h.symm
    rw [Bool.toNat_true, Finset.sum_range_succ, h,
      pos_count (Nat.lt_succ_self _) hx, ite_eq_left rfl]

end ConductorDescent.Solo
