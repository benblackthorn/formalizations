module

public import Order25PrintedOneSidedStatement
import Order25PrintedOneSidedSolution

/-! Check the one-sided example at the specified fifth-root character. -/

public section

namespace LegendrePairs.Order25.FifthCensus.ProfileData.OneSided

open GapPair.Projected.FourierRigidity.TableProjective (Moves ProjectiveWord)

/-- Interchanging the two physical shores changes the printed ordered pair. -/
theorem untransposed_shore_exchange_refuted :
    kernelOrders printedOneSidedWord ≠ (1,5) := by
  intro h
  have e := congrArg Prod.fst h
  change Nat.card {q : ProjectiveWord // Moves printedOneSidedWord q} = 1 at e
  obtain ⟨x, y, hxy⟩ := printedOneSidedTwoRowShifts
  exact hxy ((Nat.card_eq_one_iff_unique.mp e).1.elim x y)

/-- Both physical key readings and the two ordered shore counts on the same board. -/
theorem printedOneSided_literal :
    printedOneSidedDirections 0 0 = 1 ∧ printedOneSidedDirections 1 0 = 0 ∧
      kernelOrders printedOneSidedWord = (5,1) ∧
      kernelOrders (fun i j => printedOneSidedWord j i) = (1,5) := by
  have h := printedOneSidedTranslation
  exact ⟨by decide, by decide, h.2.1, h.2.2⟩

/-- The native counts come from a Butson panel, not just an exponent array. -/
theorem printedOneSidedNative_literal :
    butson (panel printedOneSidedDirections 0) ∧ printedOneSidedDirections 0 0 = 1 ∧
      printedOneSidedDirections 1 0 = 0 ∧ kernelOrders printedOneSidedWord = (5,1) ∧
      kernelOrders (fun i j => printedOneSidedWord j i) = (1,5) := by
  obtain ⟨hb,hr,hc⟩ := printed_one_sided_native
  exact ⟨hb, by decide, by decide, Prod.ext hr hc, Prod.ext hc hr⟩

end LegendrePairs.Order25.FifthCensus.ProfileData.OneSided
