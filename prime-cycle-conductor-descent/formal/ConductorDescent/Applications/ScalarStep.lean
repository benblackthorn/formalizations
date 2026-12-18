module

public import ConductorDescent.Applications.ScalarEntry

/-!
# Testing adjacent scalar entries

Check short successive blocks of comparisons. In a block
of equal scores the first state must persist. Every record
with a retention mark must occur in the proposed output.
-/

public section

namespace ConductorDescent.Pentagon.Scalar

/-- A marked record has to be present in the report. -/
@[expose]
def listed (xs : List ℕ) (x : ℕ) :=
  decide (x%base < capacity) || xs.contains (x%base%capacity)

/-- A strict increase, with a common state when the scores agree. -/
@[expose]
def advance (p : ℕ) (xs : List ℕ) (x y : ℕ) :=
  decide (x < y) && listed xs y &&
    (decide (x/base < y/base) || state p (x%base) == state p (y%base))

/-- Test `n` adjacent comparisons starting at offset `a`. -/
@[expose]
def block (p : ℕ) (xs : List ℕ) (line : ℕ → ℕ) (a : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => advance p xs (line (a+n)) (line (a+n+1)) && block p xs line a n

/-- Test adjacent comparisons in batches of at most 256. -/
@[expose]
def steps (p n : ℕ) (xs : List ℕ) (line : ℕ → ℕ) :=
  (List.range ((n+254)/256)).all fun i => block p xs line (256*i) (min 256 (n-1-256*i))

/-- Include the first entry and both endpoints of the score interval. -/
@[expose]
def check (p : ℕ) (f : ℕ → ℕ) (lo hi n : ℕ) (ws xs : List ℕ) :=
  let line := stamp f ws
  n == 0 || (decide (hi ≤ limit) && decide (lo*base ≤ line 0) &&
    decide (line (n-1) < hi*base) && listed xs (line 0) && steps p n xs line)

variable {p n i a : ℕ} {xs : List ℕ} {line : ℕ → ℕ}

private theorem from_block (h : block p xs line a n = true) (hl : a ≤ i) (hu : i < a+n) :
    advance p xs (line i) (line (i+1)) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [block, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (show i ≤ a+n by omega) with hn | rfl
    · exact ih h.2 hn
    exact h.1

theorem from_steps (h : steps p n xs line = true) (hi : i+1 < n) :
    advance p xs (line i) (line (i+1)) = true := by
  rw [steps, List.all_eq_true] at h
  exact from_block (h (i/256) (List.mem_range.mpr (by omega))) (by omega) (by omega)

theorem from_listed {ws : List ℕ} {f : ℕ → ℕ} (h : listed xs (stamp f ws i) = true)
    (hm : state p (entry ws i) = 2) : record ws i ∈ xs := by
  simp only [listed, stamp_entry, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at h
  rcases h with hl | hr
  · rw [state, ite_eq_left hl, side] at hm
    split at hm <;> contradiction
  exact hr

end ConductorDescent.Pentagon.Scalar
