module

public import BHLinearDephase
public import BHP3LevelRead
public import BHP3OrderedCells

public section

namespace BHP3Rect.Numbered
open scoped ComplexConjugate
open Stack Level Butson.LinearDephase

variable {I K : Type} [Fintype I] [Field K]

theorem rows_read (σ : K →+* ℂ) (χ : Phase ℂ) (A : I → I → F) (a : I) :
    rows σ (entries χ A) ⊓ anchored K a = tangent σ χ A ⊓ anchored K a := by
  apply Submodule.ext
  intro X
  exact (anchored_entries χ A σ a X).symm

end BHP3Rect.Numbered
