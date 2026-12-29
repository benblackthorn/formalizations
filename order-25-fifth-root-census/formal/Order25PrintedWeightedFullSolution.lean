module

public import Order25PrintedWeightedFullStatement
public import Order25PrintedWeightedTransportEquivs
import Order25PrintedWeightedOperatorSolution

/-! Verify the pointwise action, Fourier change of coordinates and weighted permutation
formula. -/

public section
noncomputable section

namespace LegendrePairs.Order25.FifthCensus.GapData

open GapPair (V)

/-- The original action formula and the two concrete equivalences. -/
theorem printed_weighted_full_native :
    printedWeightedOperatorClaim ∧
    Function.Bijective (fun M : V => printedOrderedFourierEquiv M) ∧
    ∀ (w : Fˣ) (P : F → Equiv.Perm F),
      Function.Bijective (fun z => printedWeightedSlotEquiv w P z) :=
  ⟨printedWeightedOperator, printedOrderedFourierEquiv.bijective,
    fun w P => (printedWeightedSlotEquiv w P).bijective⟩

/-- All three clauses in the same original ordered vocabulary. -/
theorem printedWeightedFull : printedWeightedFullClaim := by
  refine ⟨printed_weighted_full_native.1, ?_, ?_⟩
  · have h :
        (fun (M : V) (z : WeightedPaperSlot) =>
          weightedVelocityFourier M z.1 z.2.1 z.2.2.1 z.2.2.2) =
        (fun M => (printedOrderedFourierEquiv M)) := by
      funext M z
      rcases z with ⟨s,d,k,x⟩
      exact (printedOrderedFourierEquiv_read M s d k x).symm
    rw [h]
    exact printed_weighted_full_native.2.1
  · intro w P
    have h : Function.Bijective (printedWeightedNext w P) := by
      have h₀ : Function.Bijective (fun z => printedWeightedSlotEquiv w P z) :=
        printed_weighted_full_native.2.2 w P
      simpa only [printedWeightedSlotEquiv_read] using h₀
    exact h

end LegendrePairs.Order25.FifthCensus.GapData
end
