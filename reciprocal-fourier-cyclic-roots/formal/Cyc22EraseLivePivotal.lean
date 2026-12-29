module

public import Cyc22EraseLivePivots
public import Cyc22EraseNarrowRadial

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
open scoped BigOperators Classical
open Cyc22.LengthInterface.Boundary

variable {q : ℂ} {A V : Finset G}

theorem pivotal (hq : IsPrimitiveRoot q 22) (short : Split.width V = 2)
    (hit : (A,V) ∈ motionCell q (2,Split.width A,2,1)) : Radial q A V := by
  have src := (recover_seats hq short hit).1
  have found := locate_pivot hq one short hit
  obtain ⟨i,a,b,_,_,hr,_,law⟩ := normalized hq src found
  exact law.mp (Narrow.radial i _ hr)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
end
