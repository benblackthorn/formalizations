module

public import Order25PrintedCrossedPhysicalSolution

/-! Test the translation case and distinguish the two axis conventions on a specific page. -/

public section
noncomputable section
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale
namespace Affine

open TransposeJoin PhysicalCross
open LegendrePairs.Order25.FifthCensus.ProfileData (PhysicalPhaseBoard)

/-- Translation after the flip fixes the class of the test page. Interchanging the roles of the
axes changes its class. -/
theorem printedCrossedPhysical_translation :
    (∃ U : Submodule Five PlainPage, label testBoard ∈ U ∧ Module.finrank Five U = 2) ∧
    (∀ X : PhysicalPhaseBoard, label X = label testBoard →
      label (fun i => X (i.2,i.1+1)) = label testBoard) ∧
    label testBoard ≠ label (fun i => testBoard (i.2+1,i.1)) := by
  let c : Aff := (⟨1,(by decide)⟩,1)
  have t : crossedType c = 1 := (show crossedType (⟨1,(by decide)⟩,1) = 1 by decide)
  refine ⟨?_,?_,swapped_axis_counterexample.2⟩
  · obtain ⟨_,_,_,fixed⟩ := printedCrossedPhysical.2.2
    obtain ⟨U,hU,dU⟩ := fixed c
    rw [t] at dU
    refine ⟨U,(hU testBoard).mpr ?_,dU⟩
    change label testBoard = label (fun i => testBoard (i.2,1*i.1+1))
    simpa only [one_mul] using swapped_axis_counterexample.1
  · obtain ⟨T,ev,act,_⟩ := crossed_physical_native.2.2
    have v : T testGrid = label testBoard := ev testGrid
    intro X hx
    have e := act c X
    change label (fun i => X (i.2,1*i.1+1)) = T (J 1 1 (T.symm (label X))) at e
    rw [hx,← v,T.symm_apply_apply,test_fixed] at e
    simpa only [one_mul] using e.trans v

/-- No linearly relabelled copy with the prescribed monomial coordinates
can satisfy the conjectured conjugacy with the translation on the wrong axis. -/
theorem crossed_physical_axis_refuted :
    ¬ ∃ T : Grid ≃ₗ[Five] PlainPage,
      (∀ b : Grid, T b = label (fun i => face b i.2 i.1)) ∧
      (∀ c : Aff, ∀ X : PhysicalPhaseBoard,
        label (fun i => X (c.1.val*i.2+c.2,i.1)) =
          T (J c.1.val c.2 (T.symm (label X)))) := by
  rintro ⟨T,ev,act⟩
  have v : T testGrid = label testBoard := ev testGrid
  have e := act (⟨1,(by decide)⟩,1) testBoard
  change label (fun i => testBoard (1*i.2+1,i.1)) =
    T (J 1 1 (T.symm (label testBoard))) at e
  rw [← v,T.symm_apply_apply,test_fixed] at e
  apply swapped_axis_counterexample.2
  simpa only [one_mul] using v.symm.trans e.symm

end Affine
end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale
end
