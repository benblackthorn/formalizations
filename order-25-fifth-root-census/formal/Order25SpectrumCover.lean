module

public import Order25SpectrumNormal
import Order25LinesRecognition
import Order25OverlapPhysical
import Order25FifthProfileChart
import Order25GapPairOrdinaryAngular

public section

/- Both directions of the full spectral cover; the table is the same
   SixTables.member used by the ordered-cell reader. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

open SixTables (member code)
open General (letter basic)

theorem six_spectra (n : Fin 6) : (angular phase (member n) 1).charpoly = fourier := by
  rw [members]
  exact at_sparse _ _ _

theorem compressed (T : PhaseTable) (zero : ∀ a p, General.UniformCase.bill T a p=0) :
    ∃ n : Fin 6, Compare (letter basic T) (member n) := by
  let m := General.UniformCase.moment T
  obtain ⟨n,e⟩ := six (m (fun x y => x^2*y^2)) (m (fun x y => x*y^2)) (m (fun x y => x^2*y))
  exact ⟨n,compare_join (unstrip (detect zero)) (compare_reverse e)⟩

theorem spectral_cover {A : EMatrix} (hb : physicalB A) (arm : physicalR A ∨ physicalC A) :
    (angular phase A 1).charpoly = fourier ↔ ∃ n : Fin 6, Compare A (member n) := by
  constructor
  · intro h
    obtain ⟨T,m,z⟩ := (entire hb arm).mp h
    obtain ⟨n,d⟩ := compressed T z
    exact ⟨n,compare_join m d⟩
  · rintro ⟨n,d⟩
    exact (compare_angular d 1).trans (six_spectra n)

theorem row_read (n : Fin 6) : both (entries phase (member n)) := by
  rw [members]
  unfold abc
  rw [← physical_sheet]
  have d := ProfileData.ordered ProfileData.plain
    (axes (sparse (code n).1 (code n).2.1 (code n).2.2))
  exact ⟨(LegendrePairs.Order25.Lines.row_arm_iff _).mpr ⟨_,d⟩,
    (_root_.Order25.RowIncidence.Physical.original d).2.mpr (fun _ => rfl)⟩

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
end
