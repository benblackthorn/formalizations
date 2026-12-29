module

public import Cyc22SquareTenPinning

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

theorem center_read (t : Bool) (w : Frame.MapKey) :
    centered t (Frame.move w (panel t)).2 = smallShape t w.2 := by
  unfold centered
  rw [anchor_formula]
  unfold smallShape
  simp only [Frame.move,Finset.image_image]
  apply Finset.image_congr
  intro x _
  change (minor t : Z) * (Frame.fld w.1 + Frame.step w * Frame.fld x) -
    ((minor t : Z) * Frame.fld w.1 + Frame.step w * Frame.moment (panel t).2) =
      Frame.step w * ((minor t : Z) * Frame.fld x - Frame.moment (panel t).2)
  ring

/-- Only 5×5 or 10×10 slope comparisons. No arbitrary translations in this test. -/
theorem slope_unique (t : Bool) :
    ∀ i j : Fin (spanCount t),
      smallShape t (slope (t := t) i) = smallShape t (slope (t := t) j) → i = j := by
  cases t <;> decide

theorem axis_unique {t : Bool} {i j : Fin (spanCount t)} {a b : Frame.K}
    (e : (Frame.move (axis t a i) (panel t)).2 =
      (Frame.move (axis t b j) (panel t)).2) : a = b ∧ i = j := by
  have w := congrArg (centered t) e
  rw [center_read,center_read] at w
  have ij := slope_unique t i j w
  subst j
  have z := congrArg Frame.moment e
  rw [anchor_formula,anchor_formula] at z
  change (minor t : Z) * Frame.fld a + Frame.fld (slope (t := t) i).succ *
      Frame.moment (panel t).2 =
    (minor t : Z) * Frame.fld b + Frame.fld (slope (t := t) i).succ *
      Frame.moment (panel t).2 at z
  have nz : (minor t : Z) ≠ 0 := by cases t <;> decide
  have same : Frame.fld a = Frame.fld b := mul_left_cancel₀ nz (add_right_cancel z)
  exact ⟨same,rfl⟩

theorem row_unique {t : Bool} {r s : Bool} {a b : Frame.K} {i j : Fin (spanCount t)}
    (e : Frame.put r (Frame.move (axis t a i) (panel t)) =
      Frame.put s (Frame.move (axis t b j) (panel t))) : r = s ∧ a = b ∧ i = j := by
  have d : 11 - (Frame.move (axis t a i) (panel t)).1.card ≠
      (Frame.move (axis t b j) (panel t)).2.card := by
    rw [(Frame.move_cards _ _).1, (Frame.move_cards _ _).2.1]
    cases t <;> decide
  obtain ⟨r',p'⟩ := Frame.put_unique d e
  exact ⟨r',axis_unique (congrArg Prod.snd p')⟩

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
