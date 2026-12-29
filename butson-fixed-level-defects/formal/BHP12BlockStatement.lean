module

public import BHP12RatesStatement

public section

/- The block formula in Proposition 12 uses row-key order and swaps inner
   labels zero and one at block index one. No rank comparison is imported. -/
noncomputable section
namespace BHP12Block
open BHP12Rates (normalized shareLimit)

export BHPrintedPair.P12 (Array25)

export BHPrintedPair.P12 (board J ordinary equations full markedDim density maximal)

/-- Proposition 12 gives both defect densities, both shares and the largest quintic family gap. -/
@[expose] def claim : Prop :=
  normalized (full Complex.ofRealHom J) (1/10) ∧
  normalized (full (Rat.castHom ℂ) J) (1/6635520) ∧
  shareLimit (full Complex.ofRealHom J) (full (Rat.castHom ℂ) J) ∧
  shareLimit (markedDim Complex.ofRealHom J) (markedDim (Rat.castHom ℂ) J) ∧
  maximal

end BHP12Block
