module

public import BHPrintedPairStatements
public import BHP3DisplayStatement

public section

/- Register the exact level of the single attached Fourier factor.
The original asymptotic clauses are kept without alteration. -/

noncomputable section
namespace BHPrintedPair.P8.ExactClock

/-- Least level of the matrices with one attached Fourier factor at every height. -/
@[expose] def levelsWith (expected : ℕ → ℕ) : Prop :=
  ∀ (q : ℕ) [NeZero q], 8 ∣ q → ∀ r : ℕ,
    IsLeast (BHP3Printed.levels (attached q r)) (expected q)

/-- Proposition 8 together with the exact levels of the Fourier extensions. -/
@[expose] def claim : Prop := eighthRootTower ∧ levelsWith id

end BHPrintedPair.P8.ExactClock
end
