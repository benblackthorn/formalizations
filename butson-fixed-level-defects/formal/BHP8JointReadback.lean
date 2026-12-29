module

public import BHP8JointTags
public import BHP8JointModel
public import Mathlib.Data.ZMod.Units

import BHP8JointGlue

public section

/- For the order-six seed the remaining tests use the units modulo eight
   at level eight. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge.Joint

open Butson.EightMoment.Rotation (Mat Input U V receive)
open Butson.EightMoment.Rotation.Circles.Sync (letter)

variable {K L M R W J R₂ W₂ J₂ : Mat Cell}

/-- Both embedded rotation blocks carry the prescribed actions of the selected twist. -/
@[expose] def turns (a : SplitFrame K) (b : SplitFrame L) (u : (ZMod 8)ˣ) : Prop :=
  B u * a.embed = a.embed * copies 1 (angles u).1.val ∧
  B u * b.embed = b.embed * copies (parity (phase4 u)) (angles u).2.val

/-- On the complementary block the twist equals the prescribed power of the original operator. -/
@[expose] def marked (M : Mat Cell) (u : (ZMod 8)ˣ) : Prop :=
  B u * M = U^(phase4 u).val * M

/-- Generator identities on the two rotation blocks and the inverse twists on the complement. -/
structure Four (M : Mat Cell) (a : SplitFrame K) (b : SplitFrame L) : Prop where
  /-- Exponent one gives the first-axis rotations with a minus sign on the second block. -/
  one : turns a b (letter false)
  /-- Exponent three gives the second-axis rotations with a minus sign on the second block. -/
  three : turns a b (letter true)
  /-- Rotation and complementary identities for exponent five, equal to minus three modulo eight. -/
  minusThree : turns a b five ∧ marked M five
  /-- Rotation and complementary identities for exponent seven, the negative of one modulo eight. -/
  minusOne : turns a b seven ∧ marked M seven

variable (d : Input K L M R W J R₂ W₂ J₂) (a : SplitFrame K) (b : SplitFrame L)

include d in
theorem checked (p : Four M a b) (u : (ZMod 8)ˣ) :
    turns a b u ∧ marked M u := by
  rcases labels u with rfl | rfl | rfl | rfl
  · refine ⟨p.one,?_⟩
    change U * M = U^1 * M
    rw [pow_one]
  · refine ⟨p.three,?_⟩
    change V * M = U^3 * M
    exact (receive d).2.2.2.2.2.1
  · exact p.minusThree
  · exact p.minusOne

theorem generator_action {q : ℕ} [NeZero q] (h : 8 ∣ q) (p : Four M a b)
    (w : ↥(Set.univ : Set (ZMod q)ˣ)) :
    rep (dvd_trans (by decide : 4 ∣ 8) h) d a b (generator h angles w) =
      B (ZMod.unitsMap h w.val) := by
  let h4 : 4 ∣ q := dvd_trans (by decide : 4 ∣ 8) h
  let x := generator h angles w
  let v := ZMod.unitsMap h w.val
  have t : tag h4 x = phase4 v := generator_tag h w
  obtain ⟨⟨hx,hy⟩,hm⟩ := checked d a b p v
  change glue a b M (firstMatrix x) (secondMatrix h4 x) (tag h4 x) = B v
  apply on_blocks d a b
  · rw [glue_first d]
    exact hx.symm
  · rw [glue_second d, secondMatrix, t]
    exact hy.symm
  · rw [glue_last d, t]
    change B v * M = U^(phase4 v).val * M at hm
    exact hm.symm

end Butson.EightMoment.PeakBridge.Joint
end
