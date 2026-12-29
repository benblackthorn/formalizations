module

public import Order25PrintedWeightedOperatorStatement

/-! State the three parts of the weighted action on velocities. -/

public section
noncomputable section

namespace LegendrePairs.Order25.FifthCensus.GapData

/-- The pointwise action, the invertible Fourier transform and the destination permutation at
each matched embedding. -/
@[expose] def printedWeightedFullClaim : Prop :=
  printedWeightedOperatorClaim ∧
    Function.Bijective (fun (M : Matrix Site Site ℂ) (z : F × F × F × F) =>
      weightedVelocityFourier M z.1 z.2.1 z.2.2.1 z.2.2.2) ∧
    ∀ (w : Fˣ) (P : F → Equiv.Perm F),
      Function.Bijective (fun (z : F × F × F × F) =>
        let s := z.1
        let d := z.2.1
        let k := z.2.2.1
        let x := z.2.2.2
        let j := k + (w : F)*x
        let r := (P k).symm (P k s - (w : F)*d)
        (r, ((w⁻¹ : Fˣ) : F)*(P j s - P j r), j, x))

end LegendrePairs.Order25.FifthCensus.GapData
end
