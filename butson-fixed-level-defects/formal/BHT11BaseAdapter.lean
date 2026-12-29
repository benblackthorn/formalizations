module

public import BHT11ShiftSwap
public import BHP12DirectionProduct
public import BHP12ExceptionalLetter

public section

/- Base only. The direction-law column order is (x,k), not (k,x).
   No tower import, anchored dimension claim or statement selection. -/
noncomputable section
open Butson.FourierLetter
namespace Butson.ShiftChart.BaseComparison

/-- Read the unbundled Fin 5 colour on the definitionally equal
    positive ZMod carrier; arithmetic below uses ZMod 5. -/
@[expose] def colour (k s : F) : F := DirectionLaw.Exceptional.colour k s

theorem twice : ∀ k s : F, colour k (colour k s) = s := by decide

/-- Five block permutations with the transposition of zero and one only at block one. -/
@[expose] def exceptional : DirectionLaw.Family 5 := fun k =>
  ⟨colour k, colour k, twice k, twice k⟩

theorem exceptional_at (k s : F) : exceptional k s = DirectionLaw.Exceptional.colour k s := rfl

end Butson.ShiftChart.BaseComparison
end
