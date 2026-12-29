module

public import BHC5CurveRows
public import BHP3LevelCross
public import BHP3OrderedDefects

public section

namespace Butson.SheetMeasure.CurveRows

theorem attainable_eq {I : Type} (H : Matrix I I ℂ) :
    attainable H = BHP3Rect.Level.attainable H := rfl

theorem anchored_eq {ι : Type*} (K : Type*) [Field K] (a : ι) :
    anchored K a = Butson.LinearDephase.anchored K a := by
  change Submodule.span K
    (Butson.LinearDephase.anchored K a : Set (Matrix ι ι K)) = _
  rw [Submodule.span_eq]

theorem rows_eq {I K : Type} [Fintype I] [Field K]
    (σ : K →+* ℂ) (H : Matrix I I ℂ) :
    rows σ H = BHP3Rect.Numbered.rows σ H := by
  change Submodule.span K (BHP3Rect.Numbered.rows σ H : Set (Matrix I I K)) = _
  rw [Submodule.span_eq]

theorem defects_eq {I : Type} [Fintype I] (H : Matrix I I ℂ) (a : I) :
    defects H a = BHP3Rect.Numbered.defects H a := by
  unfold defects BHP3Rect.Numbered.defects
  rw [rows_eq, rows_eq, anchored_eq, anchored_eq]

end Butson.SheetMeasure.CurveRows
