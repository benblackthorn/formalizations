module

public import BHP8SyncWords
public import BHP8SyncModel

public section

/- Repeat one literal ordered word in the two moving blocks and
   the finite component. The second sign is computed, never supplied. -/
noncomputable section
namespace Butson.EightMoment.Rotation.Circles.Sync

/-- Select the first-block rotation for the chosen one of the two generators. -/
@[expose] def firstMove : Bool → Move
  | false => a₁
  | true => b₁

/-- Select the second-block rotation for the same generator choice. -/
@[expose] def secondMove : Bool → Move
  | false => a₂
  | true => b₂

variable {K L M R W J R₂ W₂ J₂ : Mat Cell}

end Butson.EightMoment.Rotation.Circles.Sync
