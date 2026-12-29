module

public import BHT10InversionComparison
public import BHT4DisplayBoard
public import BHP3OrderedDefects
import BHP3DisplaySquare
import BHC5CurveRowsPhysical

public section

noncomputable section
namespace BHT10Inversion.Ten
open BHP3Rect Butson.LinearDephase
open Butson.OrderedFive.Display (board)
open Butson.SheetMeasure
open BHP3CRT.DisplaySquare (displayed)

variable {I : Type} [Fintype I]

/-- Real and rational dimensions after setting the designated row and column to zero. -/
@[expose] def pairAt (H : Matrix I I ℂ) (a : I) : ℕ × ℕ :=
  (marked Complex.ofRealHom H a, marked (Rat.castHom ℂ) H a)

private theorem one_field {F : Type} [Field F]
    (σ : F →+* ℂ) (H : Matrix I I ℂ) (a : I) :
    marked σ H a = Module.finrank F ↥(Numbered.rows σ H ⊓ anchored F a) := by
  let T := Numbered.rows σ H ⊓ anchored F a
  have e : Submodule.span F (T : Set _) = T := by rw [Submodule.span_eq]
  exact congrArg (fun U : Submodule F (Matrix I I F) => Module.finrank F ↥U) e

theorem comparison_at (H : Matrix I I ℂ) (a : I) :
    pairAt H a = Numbered.defects H a :=
  Prod.ext (one_field Complex.ofRealHom H a) (one_field (Rat.castHom ℂ) H a)

theorem inversion : pairAt (seed 5) (false,0) = (10,5) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact (comparison 5 (by decide)).2.2.2.2.2.2.2 rfl

theorem section_five : pairAt board (false,0) = (0,0) := by
  exact (comparison_at board (false,0)).trans
    ((CurveRows.defects_eq board (false,0)).symm.trans displayed.1)

end BHT10Inversion.Ten
