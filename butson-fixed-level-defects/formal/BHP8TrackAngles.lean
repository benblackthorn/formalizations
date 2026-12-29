module

public import BHP8Cartesian
public import BHP8PeakAngles
public import BHP8SyncActions
public import Mathlib.Topology.Constructions

public section

/- The map to the oblique actions is faithful in the standard angles.
   Both angles are proper; the sign in the second physical block is
   supplied by t modulo four, never included in the second angle. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge.Joint

open Butson.EightMoment.Rotation.Circles
open Butson.EightMoment.Rotation.Circles.Sync
  (Move letter firstMove secondMove)

variable {c t : ℝ} (s : Frame c t)

/-- Express a Cartesian rotation as a transformation in the chosen oblique frame. -/
@[expose] def view (X : SO3) : Move := s.push (Cartesian.toCartesian X)

theorem view_direct (X : SO3) : Direct c t (view s X) :=
  s.push_proper (Cartesian.proper X)

theorem view_one : view s 1 = id := by
  funext p
  simp [view, Frame.push, Cartesian.toCartesian_one]

theorem view_mul (X Y : SO3) : view s (X*Y) = view s X ∘ view s Y := by
  unfold view
  rw [Cartesian.toCartesian_mul, s.push_comp]

theorem view_cont (hs : Continuous s.xyz) : Continuous (view s) := by
  apply continuous_pi
  intro p
  exact hs.comp ((continuous_apply (s.xyz.symm p)).comp Cartesian.continuous)

theorem view_inj : Function.Injective (view s) := by
  intro X Y e
  apply Cartesian.injective
  funext p
  have h := congrFun e (s.xyz p)
  simp only [view, Frame.push, Equiv.symm_apply_apply] at h
  exact s.xyz.injective h

/-- Realize a proper oblique transformation by a special orthogonal matrix. -/
def lift {f : Move} (hf : Direct c t f) : SO3 :=
  Classical.choose (Cartesian.realize (s.pull_proper hf))

theorem view_lift {f : Move} (hf : Direct c t f) : view s (lift s hf) = f := by
  have e : Cartesian.toCartesian (lift s hf) = s.pull f :=
    Classical.choose_spec (Cartesian.realize (s.pull_proper hf))
  rw [view, e, s.push_pull]

theorem first_direct (i : Bool) : Direct (-2/3) (-1/5) (firstMove i) := by
  cases i
  · exact direct_first _ _
  · exact direct_second _ _

theorem second_direct (i : Bool) : Direct 0 (1/3) (secondMove i) := by
  cases i
  · exact direct_first _ _
  · exact direct_second _ _

/-- Joint rotation pair for one of the two basic generator choices. -/
@[expose] def pair (i : Bool) : SO3 × SO3 :=
  (lift First.chart (first_direct i), lift Second.chart (second_direct i))

/-- Assign the four unit twists to the two rotation pairs and their inverses. -/
def angles (u : (ZMod 8)ˣ) : SO3 × SO3 :=
  match u.val.val with
  | 1 => pair false
  | 3 => pair true
  | 5 => (pair true)⁻¹
  | _ => (pair false)⁻¹

theorem four (u : (ZMod 8)ˣ) :
    u.val.val = 1 ∨ u.val.val = 3 ∨ u.val.val = 5 ∨ u.val.val = 7 := by
  have h : ∀ a b : ZMod 8, a*b = 1 →
      a.val = 1 ∨ a.val = 3 ∨ a.val = 5 ∨ a.val = 7 := by decide
  exact h u.val u.inv u.val_inv

theorem angles_letter (i : Bool) : angles (letter i) = pair i := by
  cases i <;> rfl

theorem angles_five {u : (ZMod 8)ˣ} (h : u.val.val = 5) :
    angles u = (pair true)⁻¹ := by rw [angles, h]; rfl

theorem angles_seven {u : (ZMod 8)ˣ} (h : u.val.val = 7) :
    angles u = (pair false)⁻¹ := by rw [angles, h]; rfl

end Butson.EightMoment.PeakBridge.Joint
end
