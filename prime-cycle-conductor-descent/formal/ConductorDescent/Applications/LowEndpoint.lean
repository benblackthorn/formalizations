module

public import ConductorDescent.Applications.LowProposal

/-!
# The empty final interval of time signatures

The initial signature above the eighteen-bit range closes the
last interval with an empty bank.
-/

public section

namespace ConductorDescent.Nineteen.Low.Check

theorem endpoint : Window 262144 0 0 := by
  refine verified ((proposal 262144 []).getD 0 (0, [])) ?_
  change audit 262144 0 0 0 [] = true
  simp only [audit, pow_zero, Nat.sub_self, Nat.and_zero]
  decide +kernel

end ConductorDescent.Nineteen.Low.Check
