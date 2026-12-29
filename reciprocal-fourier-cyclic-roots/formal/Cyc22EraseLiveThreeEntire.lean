module

public import Cyc22EraseLiveThreeJoin
public import Cyc22EraseLiveTwinCover

public section

/- All ordered live masks, including both orientations, at the original
   primitive root. No cardinal or numerical mask hypothesis. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveBridge
open scoped BigOperators Classical

attribute [local irreducible] roster

theorem radial_all {q : ℂ} (hq : IsPrimitiveRoot q 22) : Transversality q :=
  after_three hq (fun _ _ n h => LiveFour.Twin.test_four hq n h)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveBridge
end
