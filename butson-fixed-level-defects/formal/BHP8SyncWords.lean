module

public import BHP8CycleTrace

public section

/- Positive words in the actual two generating letters, head on the left.
   A Bool only selects the original unit 1 (false) or 3 (true). -/
noncomputable section
namespace Butson.EightMoment.Rotation.Circles.Sync

/-- Encode the two generator choices as the units one and three modulo eight. -/
@[expose] def letter : Bool → (ZMod 8)ˣ
  | false => 1
  | true => three

variable {K L M R W J R₂ W₂ J₂ : Mat Cell}

end Butson.EightMoment.Rotation.Circles.Sync
