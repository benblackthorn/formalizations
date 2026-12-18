module

public import ConductorDescent.Applications.NativeProposal

/-!
# End of the address interval

The last nonempty address is 180. The interval starting at 181
with no further addresses has zero weight.
-/

public section

namespace ConductorDescent.Nineteen.Columns

open OddCatalog

theorem endpoint {x y : ℕ} (hx : x < 19) (hy : y < 19) : Window x y 181 0 0 := by
  refine verified (proposal x y 181 0) ?_
  change audit x y 181 0 0 0 [] = true
  have hb : x < 19 ∧ y < 19 ∧ 181+0 ≤ 181 ∧ 0 ≤ width := ⟨hx, hy, by decide, by decide⟩
  simp only [audit, decide_eq_true hb, pow_zero, Nat.sub_self, Nat.and_zero]
  decide +kernel

end ConductorDescent.Nineteen.Columns
