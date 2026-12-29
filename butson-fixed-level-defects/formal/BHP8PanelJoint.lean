module

public import BHP8JointReadback

import BHP8PanelMoves
import BHP8JointPositive
import BHP8TrackAngles
import BHP8RoutedAxes
import BHP8SyncActions
import Mathlib.LinearAlgebra.Dimension.Free

public section

/- The synchronized chart uses the two specific frames from the
   simultaneous generation argument. Its second angle represents the
   proper maps for −U,−V. Restore the parity exactly once. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge.Panel
open Butson.EightMoment.Rotation.Circles.Cartesian renaming Board → MatReal

open Butson.EightMoment.Rotation (Mat block Input)
open Butson.EightMoment.Rotation.Circles
open Butson.EightMoment.Rotation.Circles.Cartesian (op)
open Butson.EightMoment.Rotation.Circles.Sync
  (letter Move)

private theorem direction {c t : ℝ} (s : Frame c t) {Y : Move}
    (hY : Direct c t Y) (x : Point) :
    s.xyz (op (Joint.lift s hY).val x) = Y (s.xyz x) := by
  have e := congrFun (Joint.view_lift s hY) (s.xyz x)
  simp only [Joint.view, Frame.push, Equiv.symm_apply_apply] at e
  exact e

private theorem odd_label (i : Bool) : parity (Joint.phase4 (letter i)) = -1 := by
  cases i
  · change parity 1 = -1
    rw [parity, ite_eq_right (by decide : ¬ ((1 : Fin 4) = 0 ∨ 1 = (2 : Fin 4)))]
  · change parity 3 = -1
    rw [parity, ite_eq_right (by decide : ¬ ((3 : Fin 4) = 0 ∨ 3 = (2 : Fin 4)))]

private theorem restore_sign {X : Mat Cell} {F : Matrix Cell TripleIndex ℂ}
    {A : MatReal} (h : (-X)*F = F*copies 1 A) : X*F = F*copies (-1) A := by
  have hs : copies (-1) A = -(copies 1 A) := by
    apply Matrix.ext
    intro i j
    change copies (-1) A i j = -(copies 1 A i j)
    by_cases e : i.1 = j.1 <;> simp [copies, e]
  rw [hs, Matrix.mul_neg, ← h, Matrix.neg_mul, neg_neg]

variable {K L M R W J R₂ W₂ J₂ : Mat Cell}

theorem joint (d : Input K L M R W J R₂ W₂ J₂) :
    ∃ a : SplitFrame K, ∃ b : SplitFrame L, Joint.Four M a b := by
  obtain ⟨⟨hk,T,hT⟩,⟨hl,P,hP⟩⟩ := physical d
  let v : Poles R := Module.finBasisOfFinrankEq ℂ (block R) hk
  let w : Poles R₂ := Module.finBasisOfFinrankEq ℂ (block R₂) hl
  let a := frame First.chart v T d.part.fst
  let b := frame Second.chart w P d.part.snd
  have first (i : Bool) :
      B (letter i) * a.embed = a.embed * copies 1 (Joint.pair i).1.val := by
    apply frame_moves First.chart v T d.part.fst
      (A := (Joint.lift First.chart (Joint.first_direct i)).val)
    intro z x
    rw [direction First.chart (Joint.first_direct i)]
    cases i
    · exact (hT z (First.chart.xyz x)).1
    · exact (hT z (First.chart.xyz x)).2
  have second (i : Bool) :
      (-B (letter i)) * b.embed = b.embed * copies 1 (Joint.pair i).2.val := by
    apply frame_moves Second.chart w P d.part.snd
      (A := (Joint.lift Second.chart (Joint.second_direct i)).val)
    intro z x
    rw [direction Second.chart (Joint.second_direct i)]
    cases i
    · exact (hP z (Second.chart.xyz x)).1
    · exact (hP z (Second.chart.xyz x)).2
  have positive (i : Bool) : Joint.turns a b (letter i) := by
    rw [Joint.turns, Joint.angles_letter, odd_label]
    exact ⟨first i, restore_sign (second i)⟩
  exact ⟨a,b,Joint.four_of_positive d a b (positive false) (positive true)⟩

end Butson.EightMoment.PeakBridge.Panel
end
