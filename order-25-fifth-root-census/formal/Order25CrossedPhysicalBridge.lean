module

public import Order25PrintedCrossedAffineDimensions

public import Order25CrossedPhysicalChart
import Mathlib.Algebra.Module.Submodule.Equiv

/-! A test page distinguishes the two choices of axis in the crossed action. -/

public section
noncomputable section
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale
namespace Affine.PhysicalCross

open TransposeJoin
open LegendrePairs.Order25.FifthCensus.ProfileData (PhysicalPhaseBoard)

/-- A page is fixed exactly when its unique nine coefficients are fixed.
The chart is not taken modulo the affine group. -/
theorem physical_fixed (c : Aff) (X : PhysicalPhaseBoard) :
    label X = label (fun i => X (i.2,c.1.val*i.1+c.2)) ↔
      chartLinear.symm (label X) = J c.1.val c.2 (chartLinear.symm (label X)) := by
  rw [action c X]
  constructor
  · intro eq
    exact (congrArg chartLinear.symm eq).trans (chartLinear.symm_apply_apply _)
  · intro eq
    exact (chartLinear.apply_symm_apply _).symm.trans (congrArg chartLinear eq)

/-- The printed table is transported on each literal slope-offset label.
The physical fixed space is the linear image of the coefficient fixed space. -/
theorem physical_affine_native :
    printedCrossedAffineClaim ∧
    ∃ E : Grid ≃ₗ[Five] PlainPage,
      (∀ b : Grid, E b = label (fun i => face b i.2 i.1)) ∧
      (∀ c : Aff, ∀ X : PhysicalPhaseBoard,
        label (fun i => X (i.2,c.1.val*i.1+c.2)) =
          E (J c.1.val c.2 (E.symm (label X)))) ∧
      ∀ c : Aff, ∃ U : Submodule Five PlainPage,
        (∀ X : PhysicalPhaseBoard,
          label X ∈ U ↔ label X = label (fun i => X (i.2,c.1.val*i.1+c.2))) ∧
        Module.finrank Five U = (![6,2,3,1,1] : Fin 5 → ℕ) (crossedType c) := by
  refine ⟨printedCrossedAffine,chartLinear,chart_read,action,?_⟩
  intro c
  obtain ⟨K,hK,dK⟩ := printedCrossedAffine.1 c
  let U := K.map chartLinear.toLinearMap
  refine ⟨U,?_,(chartLinear.ofSubmodules K U rfl).finrank_eq.symm.trans dK⟩
  intro X
  rw [physical_fixed c X,← hK]
  change label X ∈ K.map chartLinear.toLinearMap ↔ _
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨b,hb,e⟩
    change chartLinear b = label X at e
    rw [← e,chartLinear.symm_apply_apply]
    exact hb
  · intro hx
    exact ⟨chartLinear.symm (label X),hx,chartLinear.apply_symm_apply _⟩

/-- The translated page uses coefficient rows (0,4,2), (1,4,0), (2,0,0). -/
@[expose] def testGrid : Grid := ((0,4,2),(1,4,0),(2,0,0))

/-- A board whose class is fixed by (x,y) ↦ (y,x + 1) and moves under (x,y) ↦ (y + 1,x). -/
@[expose] def testBoard : PhysicalPhaseBoard := fun i => face testGrid i.2 i.1

theorem test_fixed : J 1 1 testGrid = testGrid := by decide

/-- For the test page, acting on the first variable and acting on the second give different
answers to the fixed-class test. -/
theorem swapped_axis_counterexample :
    label testBoard = label (fun i => testBoard (i.2,i.1+1)) ∧
    label testBoard ≠ label (fun i => testBoard (i.2+1,i.1)) := by
  have v : chartLinear testGrid = label testBoard := chart_read _
  have h : chartLinear.symm (label testBoard) = testGrid := by
    rw [← v,chartLinear.symm_apply_apply]
  constructor
  · have eq := action ((⟨1,by decide⟩,1) : Aff) testBoard
    change label (fun i => testBoard (i.2,1*i.1+1)) =
      chartLinear (J 1 1 (chartLinear.symm (label testBoard))) at eq
    rw [h,test_fixed] at eq
    simpa only [one_mul] using v.symm.trans eq.symm
  · have eq := ordered_pullback 1 1 1 0 testBoard
    rw [h] at eq
    have wrong : label (fun i => testBoard (i.2+1,i.1)) =
        chartLinear (crossed 1 1 1 0 testGrid) := by
      simpa only [one_mul,add_zero] using eq
    intro bad
    have e : testGrid = crossed 1 1 1 0 testGrid :=
      chartLinear.injective ((v.trans bad).trans wrong)
    have unequal : testGrid.1.1 ≠ (crossed 1 1 1 0 testGrid).1.1 := by decide
    exact unequal (congrArg (fun b : Grid => b.1.1) e)

end Affine.PhysicalCross
end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale
end
