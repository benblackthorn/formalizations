module

public import Order25SpectrumLocalRanks
public import Order25OrbitDigitBallot
import Order25LabelsDigitUnique

public section

/- The identity reader is proved on the six literal digit boards.
   Across-placement uniqueness separates ordinary classes; transpose is computed on entries. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

open SixTables (member)
open LegendrePairs.QuinticTranslation
export LegendrePairs.QuinticTranslation.DigitSix.Support (mirror)

theorem own_read (n : Fin 6) :
    DigitSix.scan (DigitSix.original n) (Equiv.refl _) (Equiv.refl _) = some n := by
  apply (DigitSix.scan_iff _ _ _ _).mpr
  constructor
  · intro i j
    exact (show ∀ x : F, x.val < 5 by decide) (member n i j)
  · intro i j
    unfold DigitSix.corner
    rw [DigitSix.original_digits]
    simp [DigitSix.o,member]

theorem ordinary_index (i j : Fin 6) : Compare (member i) (member j) ↔ i=j := by
  constructor
  · intro h
    obtain ⟨r,t,a,b,e⟩ := compare_iff.mp h
    have cross := DigitSix.Placement.across (own_read i) (own_read j)
    rw [DigitSix.original_digits,DigitSix.original_digits] at cross
    exact cross.mp ⟨⟨r,t,a,b⟩,e⟩
  · rintro rfl
    exact compare_self _

theorem reflected (i : Fin 6) : transposed (member i) = member (mirror i) := by
  funext x y
  exact (DigitSix.Support.mirror_cell i x y).symm

theorem indices (i j : Fin 6) :
    (Compare (member i) (member j) ↔ i=j) ∧
    (Spectra.join (member i) (member j) ↔ Spectra.merge i j) := by
  refine ⟨ordinary_index i j,?_⟩
  change (Compare (member i) (member j) ∨ Compare (transposed (member i)) (member j)) ↔ _
  rw [reflected,ordinary_index,ordinary_index]
  exact (show ∀ i j : Fin 6, (i=j ∨ mirror i=j) ↔ Spectra.merge i j by decide) i j

theorem eligible_row (i : Fin 6) : Spectra.scope (member i) := by
  obtain ⟨⟨b,r⟩,_⟩ := row_read i
  exact ⟨b,Or.inl r⟩

theorem indexed (i : Fin 6) : Spectra.spectral (member i) ∧
    defect ℝ phase (member i) = 96 ∧ defect ℚ phase (member i) = Spectra.rationalAt i :=
  by
    refine ⟨⟨eligible_row i,?_⟩,marked_ranks i⟩
    rw [← positive_angle]
    exact six_spectra i

theorem class_read (A : EMatrix) (h : Spectra.scope A) (i : Fin 6) (e : Compare A (member i)) :
    defect ℝ phase A = 96 ∧ defect ℚ phase A = Spectra.rationalAt i := by
  rw [compare_defect e (physical_complete h.1) ℝ,compare_defect e (physical_complete h.1) ℚ]
  exact marked_ranks i

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
end
