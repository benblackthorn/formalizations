module

public import ButsonSeedsSolution
public import BHP3DisplayWitness
public import BHT4DisplayWitness
public import BHC5DisplayWitness
public import BHP6DitaControl
public import BHT10NumberedSolution
import BHP3DisplaySolution
import BHT4DisplaySolution
import BHC5DisplaySolution
import BHP6DitaSolution
import BHT10NamedContrasts
import BHT10InversionContrast

/-! Concrete instances of the comparison theorems. -/

public section

namespace BHP3Printed.Witness
open Butson.OrderedFive.Display (Slot board)
open Butson.SheetMeasure.CurveRows (defects)

theorem orderHundred :
    BH board 5 ∧ BH square 5 ∧
    IsLeast (levels board) 5 ∧ IsLeast (levels square) 5 ∧
    defects board (false,0) = (0,0) ∧
    defects square ((false,0),(false,0)) = (419,259) ∧
    Fintype.card Slot = 10 ∧ Fintype.card (Slot × Slot) = 100 := by
  obtain ⟨base, raised, _, _, n₂, n₁, seedBH, squareBH⟩ :=
    BHP3Printed.physical
  have h := ButsonDefectSeeds.isolatedSeedSquare
  unfold statement at h
  exact ⟨seedBH, squareBH, h.2.2.1, h.2.2.2.1, base, raised, n₁, n₂⟩

end BHP3Printed.Witness

namespace BHT4Printed.Witness

theorem heightTwo :
    Fintype.card (Word 2) = 100 ∧ levelFive 2 := by
  have native := (BHT4Printed.all_marks first).2.2.2.2 2 (by decide)
  have printed : statementAt first := ButsonDefectSeeds.fifthTensorTower
  have at_two := printed.2.2.2.2 2 (by decide)
  exact ⟨native.1.trans (by decide), at_two.2⟩

end BHT4Printed.Witness

namespace BHC5Printed.Witness
open Butson.SheetMeasure

theorem clockFive :
    ∃ b : ℝ, 0 < b ∧
      share (ι := BHT4Printed.Word) BHT4Printed.power BHT4Printed.first b ∧
      ∃ m : ℕ, 0 < m ∧ m ∣ 5 ∧
        IsLeast (levels (ordinary 5 1)) 5 ∧
        share (ι := Word 5) (ordinary 5) (first 5) (b / (m : ℝ)) := by
  have divisible : 5 ∣ (5 : ℕ) := dvd_refl _
  have height : 0 < (1 : ℕ) := by decide
  obtain ⟨_, _, _, clocks⟩ := BHC5Printed.all_marks
  obtain ⟨_, _, _, levels5, _⟩ := clocks 5 divisible
  obtain ⟨b, hb, bare, read⟩ := ButsonDefectSeeds.fourierInflation
  obtain ⟨m, hm, divides, level, limit⟩ := read 5 divisible
  exact ⟨b, hb, bare, m, hm, divides, ⟨(levels5 1 height).1, (level 1 height).2⟩, limit⟩

end BHC5Printed.Witness

namespace BHP6.Dita.Control
open Complex Site
open BHMain.Exceptional
open scoped ComplexConjugate

theorem cubicParameter : ‖cube‖ = 1 ∧ cube^3 = 1 ∧ cube^4 ≠ 1 ∧
    held ofRealHom (board cube) o o = 4 ∧ held (Rat.castHom ℂ) (board cube) o o = 1 := by
  obtain ⟨unit, three, bad, real, _⟩ := cube_order
  have rat := (ButsonDefectSeeds.ditaDefects cube unit).2 ⟨3, by decide, three⟩
  rw [same_dimension (Rat.castHom ℂ)] at rat
  exact ⟨unit, three, bad, real, by simpa only [ite_eq_right bad] using rat⟩

end BHP6.Dita.Control

namespace BHT10Inversion.Examples.Solution
open Butson.OrderedFive.Display (board)
open scoped ComplexConjugate

theorem primeFive :
    Nat.Prime 5 ∧ 5 ≤ (5 : ℕ) ∧ Fintype.card (Axis 5) = 10 ∧
    (∀ i c, seed 5 i c * conj (seed 5 i c) = 1) ∧
    (∀ i c, (seed 5 i c)^10 = 1) ∧
    (∀ i k, (∑ c, seed 5 i c * conj (seed 5 k c)) =
      if i = k then ((10 : ℕ) : ℂ) else 0) ∧
    full Complex.ofRealHom (seed 5) = 29 ∧
    full (Rat.castHom ℂ) (seed 5) = 24 ∧
    atOrigin (seed 5) = (10,5) ∧
    atOrigin (seed 5) ≠ atOrigin reference ∧
    atOrigin (seed 5) ≠ atOrigin board ∧
    (atOrigin reference).2 = 0 ∧ atOrigin board = (0,0) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨n,u,p,g,e,j,_,m⟩ := numbered.1 5 (by decide)
  have e4 : full Complex.ofRealHom (seed 5) = (9*5-3)/2 + gamma 4 := e
  rw [zero_slot.2.1] at e4
  exact ⟨by decide, by decide, n, u, p, g, e4, j, m rfl,
    ButsonDefectSeeds.defectInversion.2.1, ButsonDefectSeeds.defectInversion.2.2,
    signed_second, Ten.section_five⟩

end BHT10Inversion.Examples.Solution
