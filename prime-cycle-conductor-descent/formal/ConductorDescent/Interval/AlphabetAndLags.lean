module

public import ConductorDescent.Statements.Descent
public import ConductorDescent.Statements.Interval
public import ConductorDescent.Statements.CyclicOperations
public import ConductorDescent.Statements.Eight
public import ConductorDescent.Interval.Alphabet
public import ConductorDescent.Interval.Cyclic
public import ConductorDescent.Interval.Eight
public import ConductorDescent.Interval.ExceptionalBounds
public import ConductorDescent.Interval.Normalization
public import ConductorDescent.Interval.Primary
import Mathlib.Tactic.NormNum

/-!
# Projection, normalization and cyclic lags
-/

public section

namespace ConductorDescent

universe u

theorem projection_preserves_cycles_statement : ProjectionPreservesCycles.{u} :=
  projection_preserves_cycles

/-- Some vanishing list of roots no longer sums to zero after primary projection. -/
theorem projection_can_change_sums :
  ∃ k r m : ℕ, 0 < k ∧ r.Prime ∧ r ∣ k ∧ 0 < m ∧
    ∃ W : Fin m → ℂ, IsRow k W ∧ rowSum W = 0 ∧ rowSum (primaryProjection k r ∘ W) ≠ 0 := by
  obtain ⟨hw, hz, hp⟩ := projection_of_fifths
  exact ⟨15, 3, 5, by decide, by decide, by decide, by decide, _, hw, hz,
    hp.trans_ne (by norm_num)⟩

theorem projection_can_change_sums_statement : ProjectionCanChangeSums := projection_can_change_sums

theorem normalization_fibres_statement : NormalizationFibres.{u} := normalization_fibres

theorem alphabet_powers_statement : AlphabetPowers := alphabet_powers

theorem cyclic_lags_statement : CyclicLags := cyclic_lags

theorem cyclic_operations_statement : CyclicOperations := cyclic_operations

theorem exceptional_lifts_statement : ExceptionalLifts := exceptional_lifts

theorem order_eight_examples_statement : OrderEightExamples := order_eight_examples

end ConductorDescent
