module

public import BHP8TrackAngles
public import BHP8TrackImage

import BHP8TrackStarts
import BHP8TurnFill

public section

/- The positive, synchronized words are dense in SO(3)² × Fin q.
   Only the two designated residue families enter the coverage proof. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge.Joint

open Butson.EightMoment.Rotation.Circles
open Butson.EightMoment.Rotation.Circles.Sync (Move)

/-- Two independent rotations and a clock of period `q`. -/
abbrev Space (q : ℕ) := Track (SO3 × SO3) q

/-- Observe the first rotation through the first oblique frame. -/
def left (x : SO3 × SO3) : Move := view First.chart x.1
/-- Observe the second rotation through the second oblique frame. -/
def right (x : SO3 × SO3) : Move := view Second.chart x.2

theorem dense {q : ℕ} [NeZero q] [IsTopologicalGroup (Space q)]
    [CompactSpace (Space q)] [FirstCountableTopology (Space q)] (h : 8 ∣ q) :
    DenseRange (denseWord (generator h angles)) := by
  refine dense_action h angles left right
    ((view_cont First.chart Turn.first_continuous).comp continuous_fst)
    ((view_cont Second.chart Turn.second_continuous).comp continuous_snd)
    (view_one First.chart) (view_one Second.chart)
    (fun x y => view_mul First.chart x.1 y.1)
    (fun x y => view_mul Second.chart x.2 y.2) ?_ ?_
    (fun x => view_direct First.chart x.1)
    (fun x => view_direct Second.chart x.2) ?_
  · intro i
    rw [angles_letter]
    exact view_lift First.chart (first_direct i)
  · intro i
    rw [angles_letter]
    exact view_lift Second.chart (second_direct i)
  · intro x y hx hy
    exact Prod.ext (view_inj First.chart hx) (view_inj Second.chart hy)

end Butson.EightMoment.PeakBridge.Joint
end
