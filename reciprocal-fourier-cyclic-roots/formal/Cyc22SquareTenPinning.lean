module

public import Cyc22SquareTenAccepted
public import Mathlib.Data.Finset.Image

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Z

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Decade
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound

/-- On the balanced shore cardinality does not reveal k. Recover the missing
key first, then read the polarity at its successor. -/
theorem hole_iff (k : Bool) (u x : Frame.K) :
    (∀ b, Split.tag b x ∉ Frame.put k (Frame.move (u,0) splitZero)) ↔ x = u := by
  constructor
  · intro absent
    obtain ⟨a,ea⟩ := (frame (u,0)).surjective x
    change Frame.aff (u,0) a = x at ea
    subst x
    have zero : ∀ t : Z, (∀ b : Bool, ¬(t ≠ 0 ∧
        Chi.chi t = if b = k then 1 else -1)) → t = 0 := by
      cases k <;> decide
    have h : a = 0 := zero a (fun b z => absent b
      ((physical_image k b (u,0) splitZero a).mpr ((center_bits k b a).mpr z)))
    rw [h]
    exact Frame.aff_zero (u,0)
  · intro hxu
    subst x
    intro b h
    have a := (physical_image k b (u,0) splitZero 0)
    rw [Frame.aff_zero] at a
    exact ((center_bits k b 0).mp (a.mp h)).1 rfl

theorem column_unique {k l : Bool} {u v : Frame.K}
    (e : Frame.put k (Frame.move (u,0) splitZero) =
      Frame.put l (Frame.move (v,0) splitZero)) : k = l ∧ u = v := by
  have uv : u = v := (hole_iff l v u).mp (by rw [← e]; exact (hole_iff k u u).mpr rfl)
  subst v
  have on : Split.tag k 1 ∈ Frame.put k splitZero := by
    apply (center_bits k k 1).mpr
    rw [ite_eq_left rfl]
    decide
  have m0 := (physical_image k k (u,0) splitZero 1).mpr on
  rw [e] at m0
  have m := (center_bits l k 1).mp ((physical_image l k (u,0) splitZero 1).mp m0)
  refine ⟨?_,rfl⟩
  by_contra ne
  rw [ite_eq_right ne] at m
  exact (by decide : Chi.chi 1 ≠ -1) m.2

/-- Number of slopes retained in the two branches. -/
@[expose] def spanCount (t : Bool) : ℕ := if t then 10 else 5
/-- Slope index embedded into the ten possible nonzero choices. -/
@[expose] def slope {t : Bool} (d : Fin (spanCount t)) : Fin 10 :=
  ⟨d.val,lt_of_lt_of_le d.isLt (by cases t <;> decide)⟩

/-- Translation and embedded slope index as a frame key. -/
@[expose] def axis (t : Bool) (a : Frame.K) (d : Fin (spanCount t)) : Frame.MapKey :=
  (a,slope (t := t) d)

/-- Scaled layer points centered by subtracting the layer moment. -/
@[expose] def centered (t : Bool) (Y : Finset Frame.K) : Finset Z :=
  Y.image fun x => (minor t : Z) * Frame.fld x - Frame.moment Y

/-- Nonzero dilation of the centered second layer of the standard panel. -/
@[expose] def smallShape (t : Bool) (d : Fin 10) : Finset Z :=
  (panel t).2.image fun x =>
    Frame.fld d.succ * ((minor t : Z)*Frame.fld x - Frame.moment (panel t).2)

theorem anchor_formula (t : Bool) (w : Frame.MapKey) :
    Frame.moment (Frame.move w (panel t)).2 =
      (minor t : Z) * Frame.fld w.1 + Frame.step w * Frame.moment (panel t).2 := by
  have card : (panel t).2.card = minor t := by cases t <;> decide
  change Frame.moment ((panel t).2.image (Frame.aff w)) = _
  unfold Frame.moment
  rw [Finset.sum_image (Frame.affine_inj w).injOn]
  change (∑ x ∈ (panel t).2, (Frame.fld w.1 + Frame.step w * Frame.fld x)) = _
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,card]
  simp [nsmul_eq_mul]

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
