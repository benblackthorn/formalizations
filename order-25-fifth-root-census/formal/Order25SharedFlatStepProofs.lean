module

public import Order25SharedFlatSteps
import Mathlib.Algebra.Field.ZMod

/-! Verify the common final pivots and residual matrices used in the rank computations. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

theorem fsp000 : StepValid (readRows fsd000.rows) fsd001 := by
  unfold StepValid
  refine ⟨?_,?_,?_⟩
  · unfold RowFormat
    decide
  · decide
  · intro r
    fin_cases r <;> (unfold StepRow; decide)

theorem fsp001 : StepValid (readRows fsd001.rows) fsd007 := by
  unfold StepValid
  refine ⟨?_,?_,?_⟩
  · unfold RowFormat
    decide
  · decide
  · intro i
    fin_cases i <;> (unfold StepRow; decide)

theorem fsp002 : StepValid (readRows fsd002.rows) fsd011 := by
  unfold StepValid
  refine ⟨?_,?_,?_⟩
  · unfold RowFormat
    decide
  · decide
  · intro i
    fin_cases i <;> (unfold StepRow; decide)

theorem fsp003 : StepValid (readRows fsd003.rows) fsd011 := by
  unfold StepValid
  refine ⟨?_,?_,?_⟩
  · unfold RowFormat
    decide
  · decide
  · intro i
    fin_cases i <;> (unfold StepRow; decide)

theorem fsp004 : StepValid (readRows fsd004.rows) fsd011 := by
  unfold StepValid
  refine ⟨?_,?_,?_⟩
  · unfold RowFormat
    decide
  · decide
  · intro i
    fin_cases i <;> (unfold StepRow; decide)

theorem fsp005 : StepValid (readRows fsd005.rows) fsd012 := by
  unfold StepValid
  refine ⟨?_,?_,?_⟩
  · unfold RowFormat
    decide
  · decide
  · intro r
    fin_cases r <;> (unfold StepRow; decide)

theorem fsp006 : StepValid (readRows fsd006.rows) fsd014 := by
  unfold StepValid
  refine ⟨?_,?_,?_⟩
  · unfold RowFormat
    decide
  · decide
  · intro r
    fin_cases r <;> (unfold StepRow; decide)

theorem fsp007 : ∀ r c, readRows fsd007.rows r c=0 := by
  intro r
  fin_cases r <;> decide

theorem fsp008 : ∀ r c, readRows fsd008.rows r c = 0 := by
  intro r
  fin_cases r <;> decide

theorem fsp009 : ∀ r c, readRows fsd009.rows r c=0 := by
  intro r
  fin_cases r <;> decide

theorem fsp010 : ∀ r c, readRows fsd010.rows r c=0 := by
  intro r
  fin_cases r <;> decide

theorem fsp011 : ∀ i j, readRows fsd011.rows i j = 0 := by
  intro i
  fin_cases i <;> decide

theorem fsp012 : ∀ r c, readRows fsd012.rows r c=0 := by
  intro r
  fin_cases r <;> decide

theorem fsp013 : ∀ r c, readRows fsd013.rows r c=0 := by
  intro r
  fin_cases r <;> decide

theorem fsp014 : ∀ r c, readRows fsd014.rows r c=0 := by
  intro r
  fin_cases r <;> decide

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
end
