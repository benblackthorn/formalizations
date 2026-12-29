module

public import Order25TableABCDefectStatement
import Order25PrintedProfileMaxima
import Order25SpectrumLocalRanks

/-! Use representative 000 to refute a uniform real defect of 95 and a swap of the rational
defects at 000 and 011. -/

public section
namespace LegendrePairs.Order25.FifthCensus.Spectra.TableABC

open GapData (defect)
open SixTables (code member)
open GapPair.Projected.General (digit_at letter)
open GapPair.Projected.FourierRigidity (printedProfile marked_ranks)

private theorem same_zero_board :
    letter (printedProfile (0 : Fin 10)) 0 = member (0 : Fin 6) := by
  have h : ∀ k s : ZMod 5, printedProfile (0 : Fin 10) k s = s := by decide
  funext i j
  rw [digit_at, h]
  simp [member, SixTables.code]; ring

/-- The original zero board has 96 real dimensions by the separate profile-cycle route. -/
theorem real_defects_95_refuted :
    ¬ (∀ n : Fin 6, defect ℝ (member n) = 95) := by
  intro wrong
  have actual : defect ℝ (member (0 : Fin 6)) = 96 := by
    rw [← same_zero_board]
    exact (GapPair.Projected.FourierRigidity.original00000_max).2
  exact (by decide : (96 : ℕ) ≠ 95) (actual.symm.trans (wrong 0))

/-- The original zero member is not the member with 20 rational dimensions. -/
theorem swap_rational_zero_and_both_refuted :
    ¬ (∀ n : Fin 6, defect ℚ (member n) =
      (if n = 0 then 20 else if n = 5 then 96 else rationalAt n)) := by
  intro wrong
  have actual : defect ℚ (member (0 : Fin 6)) = 96 := (marked_ranks (0 : Fin 6)).2
  exact (by decide : (96 : ℕ) ≠ 20) (actual.symm.trans (wrong 0))

end LegendrePairs.Order25.FifthCensus.Spectra.TableABC
end
