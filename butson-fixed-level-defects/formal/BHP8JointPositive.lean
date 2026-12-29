module

public import BHP8JointReadback
public import BHP8SyncWords

import BHP8LetterInverse
import BHP8JointGlue
import BHP8TrackAngles

public section

/- The lift at conductor eight is used only to match the four seed
   letters. The physical external clock retains the whole tick. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge.Joint

open Butson.EightMoment.Rotation (Mat Input U V receive)
open Butson.EightMoment.Rotation.Circles.Sync (letter)

/-- Joint generator of the two rotations and the matching exponent modulo eight. -/
private def point8 (u : (ZMod 8)ˣ) : Space 8 :=
  (angles u, Multiplicative.ofAdd ⟨u.val.val, ZMod.val_lt _⟩)

private theorem five_three : point8 five * point8 (letter true) = 1 := by
  apply Prod.ext
  · change angles five * angles (letter true) = 1
    rw [angles_five (u := five) (by decide), angles_letter, inv_mul_cancel]
  · change (5 + 3 : Fin 8) = 0
    decide

private theorem seven_one : point8 seven * point8 (letter false) = 1 := by
  apply Prod.ext
  · change angles seven * angles (letter false) = 1
    rw [angles_seven (u := seven) (by decide), angles_letter, inv_mul_cancel]
  · change (7 + 1 : Fin 8) = 0
    decide

variable {K L M R W J R₂ W₂ J₂ : Mat Cell}
variable (d : Input K L M R W J R₂ W₂ J₂) (a : SplitFrame K) (b : SplitFrame L)

private theorem read8 (u : (ZMod 8)ˣ) :
    rep (by decide : 4 ∣ 8) d a b (point8 u) = B u ↔ turns a b u ∧ marked M u := by
  let h : 4 ∣ 8 := by decide
  let x := point8 u
  change glue a b M (firstMatrix x) (secondMatrix h x) (tag h x) = B u ↔ _
  constructor
  · intro e
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [← e]
      exact glue_first d a b _ _ _
    · rw [← e]
      exact glue_second d a b _ _ _
    · change B u * M = U^(phase4 u).val * M
      rw [← e]
      exact glue_last d a b _ _ _
  · rintro ⟨⟨hx,hy⟩,hm⟩
    apply on_blocks d a b
    · rw [glue_first d]
      exact hx.symm
    · rw [glue_second d]
      exact hy.symm
    · rw [glue_last d]
      exact Eq.symm (show B u * M = U^(phase4 u).val * M from hm)

include d in
private theorem invert8 (u v : (ZMod 8)ˣ) (hs : u.val.val + v.val.val = 8)
    (hi : point8 v * point8 u = 1) (hp : turns a b u ∧ marked M u) :
    turns a b v ∧ marked M v := by
  apply (read8 d a b v).mp
  let Q := rep (by decide : 4 ∣ 8) d a b
  have e : Q (point8 u) = B u := (read8 d a b u).mpr hp
  calc
    Q (point8 v) = Q (point8 v) * 1 := (Matrix.mul_one _).symm
    _ = Q (point8 v) * (B u * B v) := by rw [reverse_product u v hs]
    _ = B v := by rw [← Matrix.mul_assoc, ← e, ← map_mul, hi, map_one, Matrix.one_mul]

include d in
theorem four_of_positive (p₁ : turns a b (letter false)) (p₃ : turns a b (letter true)) :
    Four M a b := by
  refine ⟨p₁,p₃,invert8 d a b (letter true) five (by decide) five_three ⟨p₃,?_⟩,
    invert8 d a b (letter false) seven (by decide) seven_one ⟨p₁,?_⟩⟩
  · change V * M = U^3 * M
    exact (receive d).2.2.2.2.2.1
  · change U * M = U^1 * M
    rw [pow_one]

end Butson.EightMoment.PeakBridge.Joint
end
