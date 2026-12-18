module

public import ConductorDescent.Statements.CyclicPairs
public import ConductorDescent.Applications.AlphabetReduction
import ConductorDescent.Interval.NineteenConclusion
import ConductorDescent.Applications.NativeExclusion
import ConductorDescent.Applications.LowExclusion

/-!
# No pair at nineteen

Enlarge the alphabet from k to 5k. Since its least prime is now five,
a pair would give one over a power of five. The modular comparison
restricts the support to two classes. Descent would then give a pair
over the fifth roots, contrary to the exact comparison.
-/

public section

namespace ConductorDescent

/-- An odd-order alphabet prime to three admits no pair on the group of order nineteen. -/
theorem no_pair_at_nineteen :
  ∀ k : ℕ, 0 < k → Odd k → ¬ (3 ∣ k) → legendrePairs k (CyclicTime 19) = ∅ := by
  intro k hk odd three
  obtain ⟨least, _, sub⟩ := fivefold_reduction k hk odd three
  by_contra ne
  obtain ⟨a, pair⟩ := Interval.Nineteen.power_pair ((by decide : Odd 5).mul odd) least.symm
    (by simp [CyclicTime]) ((Set.ne_empty_iff_nonempty.mp ne).mono sub)
  have all := (every_power_iff_native (h := 4) (by simp [CyclicTime])
    binary_support_at_nineteen).mpr no_native_at_nineteen
  exact pair.ne_empty (all a)

end ConductorDescent
