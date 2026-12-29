module

public import Cyc22EraseFourNullLine
public import Cyc22EraseFourThirtyOneLift

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
open scoped BigOperators Classical
open Cyc22.Rect.Grading.Regular
open Cyc22.Rect.Grading.Over
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame

attribute [local irreducible] roster rankTen

variable {q : ℂ} {A V : Finset G}

/-- Rank below eleven with failure of full support in the rank-ten case. -/
@[expose] def Reject (q : ℂ) (A V : Finset G) : Prop :=
  (subFourier q A V).rank < 11 ∧
    ((subFourier q A V).rank = 10 → ¬ fullSupport q (A,V))

theorem opposite (h : Reject q A V) : Reject q V A := by
  unfold Reject
  rw [flip_rank q V A]
  exact ⟨h.1, fun ten live => h.2 ten (swapped live)⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
end
