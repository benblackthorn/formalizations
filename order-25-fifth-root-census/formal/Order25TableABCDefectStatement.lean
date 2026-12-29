module

public import Order25SpectrumStatement

/-! State the two defect columns of the table of sparse representatives. -/

public section

noncomputable section
namespace LegendrePairs.Order25.FifthCensus.Spectra.TableABC

open LegendrePairs.Order25.FifthCensus.GapData (defect)
open LegendrePairs.Order25.FifthCensus.SixTables (member)
open LegendrePairs.Order25.FifthCensus.Spectra (rationalAt)

/-- The real-defect column on the six printed representatives. -/
@[expose] def printedRealDefectClaim : Prop :=
  ∀ n : Fin 6, defect ℝ (member n) = 96

/-- The rational-defect column in the printed order. -/
@[expose] def printedRationalDefectClaim : Prop :=
  ∀ n : Fin 6, defect ℚ (member n) = rationalAt n

end LegendrePairs.Order25.FifthCensus.Spectra.TableABC
end
