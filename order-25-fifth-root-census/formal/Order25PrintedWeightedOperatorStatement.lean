module

public import Order25GapPairLiteralStatement
public import Order25LinesStatement

/-! Specify the change of basis and the resulting weighted operator. -/

public section
noncomputable section

namespace LegendrePairs.Order25.FifthCensus.GapData

open Matrix

/-- The unnormalized Fourier change of coordinates on the given indices. -/
@[expose] def weightedVelocityFourier (V : Matrix Site Site ℂ) (s d k x : F) : ℂ :=
  ∑ a : Site, phase (d * a.2 - a.1 * x) * V (s, a.1) (k, a.2)

/-- The weighted operator evaluated at each coordinate. -/
@[expose] def printedWeightedOperatorClaim : Prop :=
  ∀ (w : Fˣ) (P : F → Equiv.Perm F) (D : PhaseTable)
    (V : Matrix Site Site ℂ) (s d k x : F),
    let j := k + (w : F) * x
    let r := (P k).symm (P k s - (w : F) * d)
    let d' := ((w⁻¹ : Fˣ) : F) * (P j s - P j r)
    let A := LegendrePairs.Order25.Lines.A ⟨P, fun k s => D (s, k)⟩
    let Y : Matrix Site Site ℂ := Matrix.of fun i j =>
      (angular A w⁻¹ *ᵥ (fun z => V z.1 z.2)) (i, j)
    weightedVelocityFourier Y s d k x =
      phase (((w⁻¹ : Fˣ) : F) * (D (s, j) - D (r, j) + D (r, k) - D (s, k))) *
        weightedVelocityFourier V r d' j x

end LegendrePairs.Order25.FifthCensus.GapData
end
end
