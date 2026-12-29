module

public import BHP8AxisReceive
public import BHP8EighthProjection

import BHP8CanonicalHaar
import BHP8RotationCompact
import BHP8SplitCharts
import BHP8TrackDense
import BHP8JointContinuity
import BHP8JointReadback

public section

/- Both embeddings come from the same signed physical projector data.
   The angular charts for the two actions need not be the same frames.
   All Borel and compact-group instances below are proof-local. -/
noncomputable section
namespace BHP8Eighth.Readback
open MeasureTheory
open Butson.EightMoment
open Butson.EightMoment.Rotation
open Butson.EightMoment.PeakBridge

theorem supply {q : ℕ} [NeZero q] (h : 8 ∣ q)
    {K L M R W J R₂ W₂ J₂ : Mat Cell} (d : Input K L M R W J R₂ W₂ J₂) :
    Supplied h := by
  obtain ⟨⟨a,b,c⟩,⟨u,v,j⟩⟩ := split_charts d
  let h4 : 4 ∣ q := dvd_trans (by decide : 4 ∣ 8) h
  let : IsTopologicalGroup SO3 := Canonical.rotation_group
  let : CompactSpace SO3 := Canonical.rotation_compact
  let : FirstCountableTopology SO3 := Canonical.rotation_countable
  let : IsTopologicalGroup (Multiplicative (Fin q)) := Canonical.tick_group q
  let : MeasurableSpace Circle := borel Circle
  let : BorelSpace Circle := ⟨rfl⟩
  let : MeasurableSpace SO3 := borel SO3
  let : BorelSpace SO3 := ⟨rfl⟩
  let : MeasurableSpace (Track Circle q) := borel (Track Circle q)
  let : BorelSpace (Track Circle q) := ⟨rfl⟩
  let : MeasurableSpace (Joint.Space q) := borel (Joint.Space q)
  let : BorelSpace (Joint.Space q) := ⟨rfl⟩
  let := Canonical.left_prob (Track Circle q)
  let := Canonical.left_invariant (Track Circle q)
  let := Canonical.left_prob (Joint.Space q)
  let := Canonical.left_invariant (Joint.Space q)
  let := Canonical.right_prob Circle
  let := Canonical.right_invariant Circle
  let := Canonical.right_prob SO3
  let := Canonical.right_invariant SO3
  exact Supplied.charts (h := h) (C := Track Circle q) (G := Joint.Space q) d
    (Canonical.left (Track Circle q)) (Canonical.left (Joint.Space q))
    (Canonical.right Circle) (Canonical.right SO3)
    (Cyclic.cyclicRep h4 d a b) (Cyclic.cyclicModel h4 d a b)
    (Joint.rep h4 d u v) (Joint.model h4 d u v)
    (Cyclic.unit q) (Cyclic.dense q)
    (generator h Joint.angles) (Joint.dense h)
    (Cyclic.cyclic_tick h4 d a b) (generator_tick h Joint.angles)
    (Cyclic.cyclic_rep_cont h4 d a b) (Joint.rep_cont h4 d u v)
    (Cyclic.cyclic_read h d a b c) (Joint.generator_action d u v h j)

end BHP8Eighth.Readback
