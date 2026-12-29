module

public import BHFifthStatement

import BHP12BlockSolution
import BHP12MaximumSolution
import BHP12FamilyRates
import BHPrintedPairProfiles
import BHT1GaugeCut

/-! The printed coordinates transpose and reorder the chart used to compute
the two Burnside sums. The common anchor may vary with the tensor height. -/

public section

attribute [local instance] Butson.ShiftChart.Swap.Graph.All.fivePrime

namespace Butson.Fifth

open Quintic DirectionLaw DirectionLaw.Optimizer DirectionLaw.Optimizer.Monomial
open DirectionLaw.Exceptional.PowerTrace BHPrintedPair.Transfer.Quintic
open ShiftChart.BaseComparison (exceptional)
open TensorScale.Literal.Bridge (both)
open SheetMeasure.Physical (balanced_tensor)
open TensorScale.Literal.GaugeCut (gauge_in)
open LinearDephase (tangent_finrank)

/-- Match the two conventions for the permutation in block one. -/
theorem literal : J = exceptional := by
  funext s
  apply Equiv.ext
  exact (by decide : ∀ s x : F, J s x = exceptional s x) s

/-- Burnside sums for all profiles in the original row convention. -/
theorem traces (π : Profile) (r : ℕ) :
    R π r = mass (powers π) r / cyclic π ∧ S π r = mass (image π) r / joint π := by
  have h := (both (positive_primitive 5) (FamilyRates.entries π)
    (FamilyRates.balanced π) r).1
  rw [real, rational, BHPrintedPair.P12.R, BHPrintedPair.P12.S,
    (BHP12Block.tuple_ranks Complex.ofRealHom π).1,
    (BHP12Block.tuple_ranks (Rat.castHom ℂ) π).1,
    BHP12Maximum.Readback.full_read, BHP12Maximum.Readback.full_read, h.1, h.2]
  exact ⟨FamilyRates.one_trace π r, FamilyRates.all_trace π r⟩

private theorem remove_phases {K : Type} [Field K] (π : Profile) (σ : K →+* ℂ) (r : ℕ) :
    (BHPrintedPair.P12.markedDim σ (BHPrintedPair.P12.board π) r : ℝ) =
      (BHPrintedPair.P12.full σ (BHPrintedPair.P12.board π) r : ℝ) - (2 * 25 ^ r - 1) := by
  have h := BHP12Block.every_tuple σ π r
  have hb : SheetMeasure.Physical.Balanced (BHP12Maximum.KeyFirst.indexed π) :=
    ShiftChart.balanced (positive_primitive 5) π (fun _ _ => 0)
  have hg := (tangent_finrank (BHPrintedPair.P12.zeroWord r) _
    (gauge_in (balanced_tensor hb r) σ)).1
  have size : Fintype.card (Fin r → Index) = 25 ^ r := by
    rw [Fintype.card_fun, Fintype.card_fin]
    change Fintype.card (ZMod 5 × ZMod 5) ^ r = 25 ^ r
    rw [Fintype.card_prod, ZMod.card]
  have eq := h.1.trans hg
  change _ = 2 * Fintype.card (Fin r → Index) - 1 + _ at eq
  rw [size, ← h.2] at eq
  rw [eq, Nat.cast_add, Nat.cast_sub (show 1 ≤ 2 * 25 ^ r from
    Nat.succ_le_of_lt (by positivity))]
  push_cast
  ring

/-- Removing row and column phases changes both full moments by the same amount. -/
theorem marked (π : Profile) (r : ℕ) (o : Fin r → Index) :
    R' π r o = R π r - (2 * 25 ^ r - 1) ∧ S' π r o = S π r - (2 * 25 ^ r - 1) := by
  rw [real_mark, rational_mark, real, rational]
  exact ⟨remove_phases π _ r, remove_phases π _ r⟩

end Butson.Fifth
