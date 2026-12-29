module

public import Order25SpectrumStatement
import Order25SpectrumCounts

/-! Assemble the spectral classification and determine how transposition acts on the ordinary
classes. -/

public section

namespace LegendrePairs.Order25.FifthCensus.Spectra

open GapData (EMatrix transposed angular fourier ordinaryEquiv defect signed)
open SixTables (member)
open GapPair.Projected.FourierRigidity
  (six_classes read_six indexed class_read maximum
    four_classes five_classes three_classes winners indices reflected mirror)

/-- The printed spectral classification and the literal two crossed transposes. -/
theorem classes_with_crossed_transpose :
    (count spectral ordinaryEquiv = 6 ∧
     (∀ A : EMatrix, scope A → ((angular A 1).charpoly = fourier ↔
          ∃ n : Fin 6, ordinaryEquiv A (member n))) ∧
     (∀ n : Fin 6, spectral (member n) ∧
         defect ℝ (member n) = 96 ∧ defect ℚ (member n) = rationalAt n) ∧
     (∀ A : EMatrix, scope A → ∀ n : Fin 6, ordinaryEquiv A (member n) →
         defect ℝ A = 96 ∧ defect ℚ A = rationalAt n) ∧
     IsGreatest gaps 80 ∧
     count best ordinaryEquiv = 4 ∧
     count spectral join = 5 ∧ count best join = 3 ∧
     (∀ A : EMatrix, scope A → (signed A = 80 ↔
          ∃ n : Fin 6, wins n ∧ ordinaryEquiv A (member n))) ∧
     ∀ n m : Fin 6, (ordinaryEquiv (member n) (member m) ↔ n=m) ∧
       (join (member n) (member m) ↔ merge n m)) ∧
    transposed (member 3) = member 4 ∧ transposed (member 4) = member 3 := by
  refine ⟨⟨six_classes,read_six,indexed,class_read,maximum,
    four_classes,five_classes,three_classes,winners,indices⟩,?_,?_⟩
  · simpa only [show mirror (3 : Fin 6) = 4 by decide] using reflected (3 : Fin 6)
  · simpa only [show mirror (4 : Fin 6) = 3 by decide] using reflected (4 : Fin 6)

theorem answer : claim := classes_with_crossed_transpose.1

end LegendrePairs.Order25.FifthCensus.Spectra
