module

public import BHP8CyclicModel

import BHP8JointGlue

public section

/- Two positive turns in the chosen cyclic bases. On the physical
   second summand it is -U, not U, that realizes the quarter turn. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge.Cyclic
open Butson.EightMoment.Rotation
open Butson.EightMoment.Rotation.Circles

theorem turn_point : Cartesian.op (turn (point : ℂ)) = E (-2/3) First.s :=
  by
    rw [turn_op, point_value]
    simp [phase, Complex.mul_re, Complex.mul_im]

theorem turn_i : Cartesian.op (turn Complex.I) = E 0 1 := by
  rw [turn_op]; rfl

variable {K L M R W J R₂ W₂ J₂ : Mat Cell}

/-- Frames expressing the untwisted operator on both rotation blocks. -/
structure UFrame (a : SplitFrame K) (b : SplitFrame L) : Prop where
  /-- The first block gives three copies of the rotation with cosine `-2/3`. -/
  first : U * a.embed = a.embed * copies 1 (turn (point : ℂ))
  /-- The negative of the untwisted operator gives three quarter-turns on the second block. -/
  second : (-U) * b.embed = b.embed * copies 1 (turn Complex.I)

private theorem change_sign (Z : Cartesian.Board) : copies (-1) Z = -copies 1 Z := by
  apply Matrix.ext
  intro i j
  by_cases p : i.1 = j.1 <;> simp [copies,p]

variable {q : ℕ} [NeZero q]

theorem at_one (h : 4 ∣ q) (d : Input K L M R W J R₂ W₂ J₂)
    (a : SplitFrame K) (b : SplitFrame L) (p : UFrame a b)
    (u : ↥({1} : Set (ZMod q)ˣ)) : cyclicRep h d a b (unit q u) = U := by
  apply Joint.on_blocks d a b
  · exact ((cyclicModel h d a b).first_block (unit q u)).trans p.first.symm
  · have m := (cyclicModel h d a b).second_block (unit q u)
    change cyclicRep h d a b (unit q u) * b.embed =
      b.embed * copies (parity (label h 1)) (turn (quarter (label h 1))) at m
    rw [label_one] at m
    change cyclicRep h d a b (unit q u) * b.embed =
      b.embed * copies (-1) (turn Complex.I) at m
    rw [change_sign] at m
    refine m.trans ?_
    have r : b.embed * (-copies 1 (turn Complex.I)) = -(b.embed * copies 1 (turn Complex.I)) := by
      apply Matrix.ext
      intro i j
      simp [Matrix.mul_apply,Finset.sum_neg_distrib]
    rw [r,← p.second]
    apply Matrix.ext
    intro i j
    simp [Matrix.mul_apply]
  · have m := finite_match h d a b (unit q u)
    change cyclicRep h d a b (unit q u) * M = U^(label h 1).val * M at m
    rw [label_one] at m
    change cyclicRep h d a b (unit q u) * M = U^1 * M at m
    rw [pow_one] at m
    exact m

theorem cyclic_read (h : 8 ∣ q) (d : Input K L M R W J R₂ W₂ J₂)
    (a : SplitFrame K) (b : SplitFrame L) (p : UFrame a b)
    (u : ↥({1} : Set (ZMod q)ˣ)) :
    cyclicRep (dvd_trans (by decide : 4 ∣ 8) h) d a b (unit q u) =
      B (ZMod.unitsMap h u.val) := by
  have hu : u.val = 1 := u.property
  rw [at_one (dvd_trans (by decide : 4 ∣ 8) h) d a b p u,hu,map_one]; rfl

end Butson.EightMoment.PeakBridge.Cyclic
