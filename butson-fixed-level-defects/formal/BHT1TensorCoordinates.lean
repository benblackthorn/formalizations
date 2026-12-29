module

public import BHT1TensorStatement
public import BHT1LiteralIndex

public section

namespace BHT1TensorStatement.Solution

open Butson.TensorScale
open Butson.LinearDephase (anchored)
open Butson.SheetMeasure.Moments (tensor)
open BHP3Rect.Numbered (rows)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
variable {K : Type} [Field K]

omit [Nonempty I] in
theorem same_power (H : Matrix I I ℂ) (r : ℕ) : power H r = tensor r H := rfl

omit [Nonempty I] in
theorem same_full (σ : K →+* ℂ) (H : Matrix I I ℂ) :
    full σ H = Literal.full σ H := by
  funext r
  change (Module.finrank K ↥(Submodule.span K
    (↑(rows σ (tensor r H)) : Set (Matrix (Fin r → I) (Fin r → I) K))) : ℝ) = _
  rw [Submodule.span_eq]; rfl

omit [Nonempty I] in
theorem same_primed (σ : K →+* ℂ) (H : Matrix I I ℂ)
    (a : ∀ r : ℕ, Fin r → I) : primed σ H a = Literal.primed σ H a := by
  funext r
  change (Module.finrank K ↥(Submodule.span K
    (↑(rows σ (tensor r H) ⊓ anchored K (a r)) :
      Set (Matrix (Fin r → I) (Fin r → I) K))) : ℝ) = _
  rw [Submodule.span_eq]; rfl

end BHT1TensorStatement.Solution
