module

public import Order25PrintedPlainSpectrumStatement
public import Order25PlainSpectralPage
import Order25GapPairAngular

/-! Give the sparse form of the phases with Fourier spectrum for a constant profile. -/

public section

namespace LegendrePairs.Order25.FifthCensus.Spectra.PlainSpectrum

open GapData (PhaseTable angular fourier)
open ProfileData (F Offsets entry plain)
open GapPair.Projected (positive_angle)
open GapPair.Projected.General (basic digit_at letter)
open GapPair.Projected.FourierRigidity
  (at_sparse axes plain_spectral_iff_unique_sparse_page sparse)

theorem physicalSlots (T : PhaseTable) :
    letter basic T = entry plain (axes T) := by
  funext i j
  rw [digit_at]
  change i.2*j.1 + T (i.1,j.1) + j.2*i.1 =
    i.2*j.1 + i.1*j.2 + T (i.1,j.1)
  ring

theorem nativeSparseRead (a b c : F) :
    axes (sparse a b c) = printedSparseOffset (a,b,c) := by
  funext s k
  change a*s^2*k^2 + b*s^3*k^2 + c*s^2*k^3 = s^2*k^2*(a+b*s+c*k)
  ring

theorem printed_plain_spectrum_native :
    ∀ D : Offsets, (angular (entry plain D) 1).charpoly = fourier ↔
      ∃! p : F × F × F, ProfileData.page plain (printedSparseOffset p) =
        ProfileData.page plain D := by
  intro D
  let T : PhaseTable := fun t => D t.1 t.2
  have haxes : axes T = D := rfl
  have h := plain_spectral_iff_unique_sparse_page T
  rw [positive_angle, physicalSlots, haxes] at h
  simpa only [nativeSparseRead] using h

theorem printedPlainSpectrum : printedPlainSpectrumClaim := printed_plain_spectrum_native

/-- The cubic in the column variable is genuinely allowed by the spectrum. -/
theorem printedPlainColumnCubic :
    (angular (entry plain (printedSparseOffset (0,0,1))) 1).charpoly = fourier := by
  have h := at_sparse 0 0 1
  change (GapPair.Projected.angular GapData.phase
    (letter basic (sparse 0 0 1)) 1).charpoly = fourier at h
  rw [positive_angle, physicalSlots, nativeSparseRead] at h
  exact h

end LegendrePairs.Order25.FifthCensus.Spectra.PlainSpectrum
