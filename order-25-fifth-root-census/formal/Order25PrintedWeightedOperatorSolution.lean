module

public import Order25PrintedWeightedOperatorStatement
import Order25GapPairWeightedClock

/-! Derive the weighted operator in Fourier coordinates. -/

public section
noncomputable section

namespace LegendrePairs.Order25.FifthCensus.GapData

/-- Conformance to the literal pointwise formula at the matched inverse clock. -/
theorem printedWeightedOperator : printedWeightedOperatorClaim := by
  intro w P D V s d k x
  simpa only [weightedVelocityFourier, GapPair.WeightedClock.printed_fourier_read] using!
    (GapPair.WeightedClock.printed_angular_action w P D V s d k x)

end LegendrePairs.Order25.FifthCensus.GapData
end
end
