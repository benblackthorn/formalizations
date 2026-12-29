module

public import BHP8CyclicEmbed

import BHP8JointContinuity

public section

/- The same three physical projectors, now with the chosen cyclic frames.
   The map into the joint angle carrier is not a claim of Haar equivalence. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge.Cyclic
open Butson.EightMoment.Rotation

variable {q : ℕ} [NeZero q] (h : 4 ∣ q)
variable {K L M R W J R₂ W₂ J₂ : Mat Cell}
variable (d : Input K L M R W J R₂ W₂ J₂) (a : SplitFrame K) (b : SplitFrame L)

/-- Restrict the joint representation to the circle and the associated quarter-turn. -/
@[expose] def cyclicRep : Track Circle q →* Mat Cell := (Joint.rep h d a b).comp (intoJoint h)

theorem cyclic_rep_cont (i j : Cell) :
    Continuous (fun x => cyclicRep h d a b x i j) :=
  (Joint.rep_cont h d a b i j).comp (into_cont h)

/-- Circle model with the cyclic powers synchronized with the finite coordinate. -/
@[expose] def cyclicModel : CircleModel h d (cyclicRep h d a b) where
  c := standard Circle q
  a := a
  b := b
  first_block x := (Joint.model h d a b).first_block (intoJoint h x)
  second_block x := by
    have r := (Joint.model h d a b).second_block (intoJoint h x)
    let k := label h x.2.toAdd
    change cyclicRep h d a b x * b.embed =
      b.embed * copies (parity k) (turn (fourth k : ℂ)) at r
    rw [fourth_value] at r
    exact r
  finite x := (Joint.model h d a b).finite (intoJoint h x)

theorem cyclic_tick (u : ↥({1} : Set (ZMod q)ˣ)) :
    ((cyclicModel h d a b).c.tick (unit q u)).val = (↑(u.val⁻¹) : ZMod q).val :=
  tick u

theorem finite_match (x : Track Circle q) :
    cyclicRep h d a b x * M = U^(label h x.2.toAdd).val * M :=
  (cyclicModel h d a b).finite x

end Butson.EightMoment.PeakBridge.Cyclic
