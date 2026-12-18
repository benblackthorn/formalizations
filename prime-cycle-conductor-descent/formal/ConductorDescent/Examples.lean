module

public import ConductorDescent.Results
public import ConductorDescent.OrderFive.Exponents
import Mathlib.Tactic.NormNum.Prime

/-!
# A common instance of the three theorems

Use the same pair of fifteenth-root rows throughout. Their entries lie outside the
cube roots. The abelian group of order five is solvable, so the application of
boundary descent here has no outside premise.
-/

public section

namespace ConductorDescent.Examples

open Boundary

/-- The order-five example at a concrete primitive root, including the actual pair. -/
theorem order_five_at_root :
    (first, second) ∈ legendrePairs 15 (Multiplicative (ZMod 5)) ∧
    (∀ x, first x ∉ roots 3 ∧ second x ∉ roots 3) ∧
    IsUniqueNormalizingPhase 15 first (root 15)⁻¹ ∧
    IsUniqueNormalizingPhase 15 second (root 15 ^ 2)⁻¹ :=
  (order_five_example (root 15) (root_primitive _ (by decide))).2.2

/-- Apply the two different normalizing phases at lag one in additive notation. -/
theorem phases_at_five :
    let t := Multiplicative.ofAdd (1 : ZMod 5)
    autocorrelation (phase (root 15)⁻¹ first) t = autocorrelation first t ∧
    autocorrelation (phase (root 15 ^ 2)⁻¹ second) t = autocorrelation second t := by
  have pair := order_five_at_root
  exact phase_invariance 15 (by decide) (Multiplicative (ZMod 5))
    (by rw [Fintype.card_multiplicative, ZMod.card]; decide) first second pair.1.1 pair.1.2.1
    _ pair.2.2.1.1 _ pair.2.2.2.1 _

/-- Both individual conductors and the pair conductor are three. All the group,
alphabet and normalization hypotheses hold at this same pair. -/
theorem boundary_at_five :
    (HasBoundaryNormalization 15 3 first ∧ HasBoundaryNormalization 15 3 second ∧
      rowConductor first = 3 ∧ rowConductor second = 3) ∧
    pairConductor first second = 3 ∧
    normalizedPairs 15 (Multiplicative (ZMod 5)) = normalizedPairs 3 (Multiplicative (ZMod 5)) ∧
    (legendrePairs 15 (Multiplicative (ZMod 5))).ncard =
      25 * (legendrePairs 3 (Multiplicative (ZMod 5))).ncard := by
  have ft : FeitThompson (Multiplicative (ZMod 5)) := fun _ => inferInstance
  have descent := boundary_descent 15 3 (Multiplicative (ZMod 5))
    (by decide) (by decide) (by norm_num)
    (by rw [Fintype.card_multiplicative, ZMod.card]) ft
  have rows := descent.1 first second order_five_at_root.1
  exact ⟨rows, by rw [pairConductor, rows.2.2.1, rows.2.2.2, Nat.lcm_self], descent.2⟩

end ConductorDescent.Examples
