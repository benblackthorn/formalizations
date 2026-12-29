module

public import BHP8CyclicRead
public import BHP8JointReadback

import BHP8PanelJoint
import BHP8PanelMoves
import BHP8PanelBlend
import BHP8RoutedAxes
import BHP8CyclicAxes

public section

/- A single packet, two legitimate choices of frames. The real action
   uses axes aligned to the cyclic generator; the joint chart uses the
   frames at which the simultaneous generation argument was proved. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge

open Butson.EightMoment.Rotation (Mat block Input)
open Butson.EightMoment.Rotation.Circles

variable {K L M R W J R₂ W₂ J₂ : Mat Cell}

theorem Panel.cyclic (d : Input K L M R W J R₂ W₂ J₂) :
    ∃ a : SplitFrame K, ∃ b : SplitFrame L, Cyclic.UFrame a b := by
  obtain ⟨T,P,hT,hP⟩ := Cyclic.on_axes d
  let v : Panel.Poles R := Module.finBasisOfFinrankEq ℂ (block R) (physical d).1.1
  let w : Panel.Poles R₂ := Module.finBasisOfFinrankEq ℂ (block R₂) (physical d).2.1
  refine ⟨Panel.frame First.mirror v T d.part.fst,
    Panel.frame Cyclic.upright w P d.part.snd,⟨?_,?_⟩⟩
  · apply Panel.frame_moves First.mirror v T d.part.fst
    intro z x
    rw [Cyclic.turn_point]
    exact hT z x
  · apply Panel.frame_moves Cyclic.upright w P d.part.snd
    intro z x
    rw [Cyclic.turn_i]
    exact hP z x

theorem split_charts (d : Input K L M R W J R₂ W₂ J₂) :
    (∃ a : SplitFrame K, ∃ b : SplitFrame L, Cyclic.UFrame a b) ∧
    (∃ a : SplitFrame K, ∃ b : SplitFrame L, Joint.Four M a b) :=
  ⟨Panel.cyclic d, Panel.joint d⟩

end Butson.EightMoment.PeakBridge
end
