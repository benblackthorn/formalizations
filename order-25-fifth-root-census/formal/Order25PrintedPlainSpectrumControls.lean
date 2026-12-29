module

public import Order25PrintedPlainSpectrumStatement
import Order25PrintedPlainSpectrumSolution
import Order25FifthProfileQuot
import Order25PlainStripMoments

/-! Test whether the proposed cubic term has the required moment even when the parameter count
agrees. -/

public section

namespace LegendrePairs.Order25.FifthCensus.Spectra.PlainSpectrum

open GapData (angular fourier)
open ProfileData (F Offsets entry page page_iff plain strip)
open GapPair.Projected.General.UniformCase (moment)
open GapPair.Projected.FourierRigidity
  (axes sparse sparse_moments strip_plain_moments strip_sparse_iff)

/-- One original plain board has the required spectrum and unique sparse offset. -/
theorem printedPlainSpectrum_instance :
    (angular (entry plain (printedSparseOffset (0,0,1))) 1).charpoly = fourier ∧
      ∃! p : F × F × F, page plain (printedSparseOffset p) =
        page plain (printedSparseOffset (0,0,1)) :=
  ⟨printedPlainColumnCubic, (printedPlainSpectrum (printedSparseOffset (0,0,1))).mp
    printedPlainColumnCubic⟩

/-- The page of (0,0,1) has no sparse representative with zero column-cubic coefficient. -/
theorem drop_column_cubic_refuted :
    ¬ (∀ D : Offsets, (angular (entry plain D) 1).charpoly = fourier ↔
      ∃! p : F × F, page plain (printedSparseOffset (p.1,p.2,0)) = page plain D) := by
  intro h
  obtain ⟨p, hp, _⟩ := (h (printedSparseOffset (0,0,1))).mp printedPlainColumnCubic
  have he : page plain (axes (sparse p.1 p.2 0)) =
      page plain (axes (sparse 0 0 1)) := by
    simpa only [nativeSparseRead] using hp
  have hs := (page_iff plain _ _).mp he
  exact (show (0 : F) ≠ 1 by decide) ((strip_sparse_iff p.1 p.2 0 0 0 1).mp hs).2.2

/-- A unique sparse triple represents the page of the column cubic (0,0,1). -/
theorem printedPlainSpectrumNative_instance :
    ∃! p : F × F × F, page plain (printedSparseOffset p) =
      page plain (printedSparseOffset (0,0,1)) := by
  exact
    (printed_plain_spectrum_native (printedSparseOffset (0,0,1))).mp
      printedPlainColumnCubic

/-- A test phase that replaces the last cubic term by a term of bidegree (3,3). -/
abbrev wrongCubic (p : F × F × F) : Offsets :=
  fun s k => s^2*k^2*(p.1 + p.2.1*s + p.2.2*s*k)

private theorem wrong_cubic_moment (a b c : F) :
    moment (fun t => wrongCubic (a,b,c) t.1 t.2) (fun s k => s^2*k) = 0 := by
  revert a b c
  decide

/-- The 125 parameter labels are unchanged, but the wrong cubic misses the original page. -/
theorem wrong_cubic_same_parameter_count_refuted :
    ¬ (∀ D : Offsets, (angular (entry plain D) 1).charpoly = fourier ↔
      ∃! p : F × F × F, page plain (wrongCubic p) = page plain D) := by
  intro h
  obtain ⟨⟨a,b,c⟩, hp, _⟩ :=
    (h (printedSparseOffset (0,0,1))).mp printedPlainColumnCubic
  let T : GapData.PhaseTable := fun t => wrongCubic (a,b,c) t.1 t.2
  have hs : strip plain (axes T) (axes (sparse 0 0 1)) := by
    apply (page_iff plain _ _).mp
    rw [nativeSparseRead]
    exact hp
  have he := (strip_plain_moments hs).2.2
  rw [(sparse_moments 0 0 1).2.2, wrong_cubic_moment] at he
  exact (show (1 : F) ≠ 0 by decide) he

end LegendrePairs.Order25.FifthCensus.Spectra.PlainSpectrum
