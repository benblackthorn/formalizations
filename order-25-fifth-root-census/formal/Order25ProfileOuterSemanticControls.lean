module

public import Order25PrintedProfileMaxima
import Order25GapPairGeneralPacket
import Order25GapPairLiteralSolution

/-! Refute the bound 63 for 00001 and distinguish two profiles with real defect 32. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

open General (letter)

private theorem zero00001_literal :
    letter (printedProfile 1) 0 = GapData.mate := by
  have address : ∀ k s : F, printedProfile 1 k s = GapData.specialLabel s k := by decide
  funext i j
  change letter (printedProfile 1) 0 i j = GapData.chart 0 i j
  simp only [General.digit_at,address,GapData.chart]
  ring

/-- The original 00001 zero board refutes an all-offset bound of 63. -/
theorem original00001_real_cap63_refuted :
    ¬ (∀ T : PhaseTable, GapData.defect ℝ (GapData.chart T) ≤ 63) := by
  intro bad
  have h64 : GapData.defect ℝ GapData.mate = 64 :=
    GapSolution.offFourierGap.2.2.2.2.2.1
  have actual : GapData.defect ℝ (letter (printedProfile 1) 0) = 64 := by
    rw [zero00001_literal]
    exact h64
  have upper : GapData.defect ℝ (letter (printedProfile 1) 0) ≤ 63 := by
    rw [zero00001_literal]
    exact bad 0
  rw [actual] at upper
  exact (by decide : ¬ ((64 : ℕ) ≤ 63)) upper

/-- Two original profiles share the maximum, but cannot be substituted
at this physical cell without changing the theorem's labelled witness. -/
theorem equal_count_profile_substitution_refuted :
    GapData.defect ℝ (letter (printedProfile 4) 0) = 32 ∧
    GapData.defect ℝ (letter (printedProfile 5) 0) = 32 ∧
    letter (printedProfile 4) 0 (2,0) (3,1) = 2 ∧
    letter (printedProfile 5) 0 (2,0) (3,1) = 3 ∧
    letter (printedProfile 4) 0 ≠ letter (printedProfile 5) 0 := by
  have d4 := (printed_profile_real_max (4 : Fin 10)).2
  have d5 := (printed_profile_real_max (5 : Fin 10)).2
  have e4 : letter (printedProfile 4) 0 (2,0) (3,1) = 2 := by
    rw [General.digit_at]; decide
  have e5 : letter (printedProfile 5) 0 (2,0) (3,1) = 3 := by
    rw [General.digit_at]; decide
  refine ⟨d4.trans (by decide),d5.trans (by decide),e4,e5,?_⟩
  intro same
  have cell := congrFun (congrFun same (2,0)) (3,1)
  exact (by decide : (2 : F) ≠ 3) (e4.symm.trans (cell.trans e5))

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
end
