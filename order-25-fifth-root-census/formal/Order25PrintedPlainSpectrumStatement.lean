module

public import Order25FifthProfileStatement
public import Order25GapPairLiteralStatement

/-! State the sparse description of the constant-profile Fourier spectrum. -/

public section

noncomputable section
namespace LegendrePairs.Order25.FifthCensus.Spectra.PlainSpectrum

open GapData (angular fourier)
open ProfileData (F Offsets entry page plain)

/-- The printed offset polynomial, in the original row and column order. -/
@[expose] def printedSparseOffset (p : F × F × F) : Offsets :=
  fun s k => s^2*k^2*(p.1 + p.2.1*s + p.2.2*k)

/-- The primary Fourier characteristic polynomial on the original plain profile. -/
@[expose] def printedPlainSpectrumClaim : Prop :=
  ∀ D : Offsets, (angular (entry plain D) 1).charpoly = fourier ↔
    ∃! p : F × F × F, page plain (printedSparseOffset p) = page plain D

end LegendrePairs.Order25.FifthCensus.Spectra.PlainSpectrum
end
