module

public import Cyc22Shared93Claim

public section

open scoped BigOperators

namespace Cyc22.Shared93.Digit

private def moment (n : ℕ) : Key := ∑ t : Key, t^n

@[simp] private theorem trace_0 : moment 0 = 0 := by decide
@[simp] private theorem trace_1 : moment 1 = 0 := by decide
@[simp] private theorem trace_2 : moment 2 = 0 := by decide
@[simp] private theorem trace_3 : moment 3 = 0 := by decide
@[simp] private theorem trace_4 : moment 4 = 0 := by decide
@[simp] private theorem trace_5 : moment 5 = 0 := by decide
@[simp] private theorem trace_6 : moment 6 = 0 := by decide
@[simp] private theorem trace_7 : moment 7 = 0 := by decide
@[simp] private theorem trace_8 : moment 8 = 0 := by decide
@[simp] private theorem trace_9 : moment 9 = 0 := by decide
@[simp] private theorem trace_10 : moment 10 = -1 := by decide
@[simp] private theorem trace_11 : moment 11 = 0 := by decide
@[simp] private theorem trace_12 : moment 12 = 0 := by decide
@[simp] private theorem trace_13 : moment 13 = 0 := by decide
@[simp] private theorem trace_14 : moment 14 = 0 := by decide
@[simp] private theorem trace_15 : moment 15 = 0 := by decide
@[simp] private theorem trace_16 : moment 16 = 0 := by decide
@[simp] private theorem trace_17 : moment 17 = 0 := by decide
@[simp] private theorem trace_18 : moment 18 = 0 := by decide

end Cyc22.Shared93.Digit

namespace Cyc22.Shared93.Digit

/-- Export only the two bounded consequences of the same trace facts. -/
theorem trace_low (n : ℕ) (hn : n < 10) : (∑ t : Key, t^n) = 0 := by
  change moment n = 0
  have h : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

theorem trace_shift (n : ℕ) (hn : n < 10) :
    (∑ t : Key, t^(n+9)) = if n=1 then -1 else 0 := by
  change moment (n+9) = _
  have h : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

end Cyc22.Shared93.Digit
