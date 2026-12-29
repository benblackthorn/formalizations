module

public import Cyc22EraseFourFrameWide
public import Cyc22EraseSquareWall

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Recover
open Sound

attribute [local irreducible] rankTen

/-- Requirement that rank-ten pairs in the three-one sector pass the screen. -/
@[expose] def Necessary (q : ℂ) : Prop :=
  ∀ p : Point, assignment p = (3,1) → p ∈ rankTen q → Screen p

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Recover

namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi Sound Recover

attribute [local irreducible] rankTen

open Cyc22.Rect.Grading.Over

variable {q : ℂ} {A V : Finset G}

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short
end
