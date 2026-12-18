module

public import ConductorDescent.Applications.Stabilization
public import ConductorDescent.Statements.TwentyFour
public import ConductorDescent.Statements.Nineteen
public import ConductorDescent.Applications.AtNineteen
public import ConductorDescent.Applications.AtTwentyFour
public import ConductorDescent.Statements.TwentyNine
public import ConductorDescent.Applications.LinkedFourteen

/-!
# Four, five and six pentagons

At nineteen the alphabet reduction leads to nonexistence. At
twenty-four the pentagon criterion extends the census over fifth
roots to every power of five. At twenty-nine a moving pair would lead to
one of two impossible comparisons of masks.
-/

public section

namespace ConductorDescent

theorem completed_row_sizes_statement : CompletedRowSizes := completed_row_sizes

theorem no_pair_at_nineteen_statement : NoPairAtNineteen := no_pair_at_nineteen

theorem fivefold_reduction_statement : FivefoldReduction := fivefold_reduction

theorem pentagon_descent_statement : PentagonDescent := pentagon_descent

theorem pairs_at_twenty_four_statement : PairsAtTwentyFour :=
  pairs_at_twenty_four

theorem conductors_at_twenty_nine_statement : ConductorsAtTwentyNine :=
  conductors_at_twenty_nine

theorem fixed_at_twenty_five_statement : FixedAtTwentyFive := fixed_at_twenty_five

theorem linked_four_fourteen_statement : LinkedFourFourteen := linked_four_fourteen

theorem remaining_mask_sizes_statement : RemainingMaskSizes := remaining_mask_sizes

-- The three completed lengths form an arithmetic progression.
example : Fintype.card (Option (CyclicTime 19)) + Fintype.card (Option (CyclicTime 29)) =
    2 * Fintype.card (Option (CyclicTime 24)) := by
  obtain ⟨h₁, h₂, h₃⟩ := completed_row_sizes
  rw [h₁, h₂, h₃]

end ConductorDescent
