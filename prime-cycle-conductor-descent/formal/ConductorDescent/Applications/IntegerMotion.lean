module

public import ConductorDescent.Applications.SplitPairs
public import ConductorDescent.Statements.CyclicPairs
import Mathlib.Analysis.Complex.Basic

/-!
# Motions by integer powers

The same unit parameter acts on both rows. Each site uses a
fixed integer exponent. The anchor alphabet and the largest
absolute exponent are recorded separately.
-/

public section

namespace ConductorDescent.Motion

/-- Height at each site, allowed to be negative. -/
abbrev Heights := CyclicTime 29 → ℤ

/-- The row at a given unit parameter. -/
@[expose]
noncomputable def vary (A : CyclicTime 29 → ℂ) (U : Heights) (z : ℂ) (j : CyclicTime 29) : ℂ :=
  A j * z ^ U j

/-- Integer heights admitting a nonzero reduction modulo five. -/
@[expose]
def Active (U : Heights) : Prop := ∃ j, ¬ 5 ∣ U j

/-- A bound on both absolute heights. -/
@[expose]
def Limited (U V : Heights) (M : ℕ) : Prop :=
  (∀ i, |U i| ≤ M) ∧ (∀ i, |V i| ≤ M)

/-- The anchor and the entire unit circle of pairs. -/
structure Family (A B : CyclicTime 29 → ℂ) (U V : Heights) (q : ℕ) : Prop where
  first : IsRow q A
  second : IsRow q B
  circles : ∀ z : ℂ, ‖z‖ = 1 → SplitPair 6 (vary A U z) (vary B V z)

/-- An active motion through the given alphabet, with bounded heights. -/
@[expose]
def Mobile (q M : ℕ) : Prop :=
  ∃ A B U V, Family A B U V q ∧ Limited U V M ∧ Active U ∧ Active V

theorem vary_one (A : CyclicTime 29 → ℂ) (U : Heights) : vary A U 1 = A := by
  funext i
  simp [vary]

theorem Family.normalized {A B : CyclicTime 29 → ℂ} {U V : Heights} {q : ℕ}
    (h : Family A B U V q) : (A, B) ∈ normalizedPairs q (CyclicTime 29) := by
  have hs := h.circles 1 norm_one
  rw [vary_one, vary_one] at hs
  exact hs.normalized h.first h.second

end ConductorDescent.Motion
