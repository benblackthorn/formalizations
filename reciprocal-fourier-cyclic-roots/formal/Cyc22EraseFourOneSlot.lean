module

public import Cyc22EraseFourWideMinus

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi Sound Recover

variable {q : ℂ} {w : MapKey} {p : LayerPair} {y z : Line}

/-- Difference of the two transforms at one with a character weight. -/
@[expose] def gap (q : ℂ) (w : MapKey) (y z : Line) : ℂ := ft q w y 1 - X 1 * ft q w z 1

theorem Slot.equation (h : Slot q w p y z) (hq : IsPrimitiveRoot q 22) (i : F) :
    11 * y i = (∑ j : F, z j * X (j-i)) * tau q w + gap q w y z * Sound.wave q w (-i) := by
  rw [← back_ft hq w y i, ← backX_formula hq]
  calc
    _ = (∑ t : F, X t * ft q w z t * Sound.wave q w (t*(-i))) +
        ∑ t : F, if t = 1 then gap q w y z * Sound.wave q w (-i) else 0 := by
      unfold Sound.back
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : t = 1
      · subst t
        rw [ite_eq_left rfl, one_mul, gap]
        ring
      · rw [h.equal t ht, ite_eq_right ht, add_zero]
    _ = _ := by simp [backX, Sound.back]

theorem tau_ne (hq : IsPrimitiveRoot q 22) (w : MapKey) : tau q w ≠ 0 := by
  let point : Line := fun i => if i = 0 then 1 else 0
  have unit : ft q w point 1 = 1 := by simp [ft, point, ite_mul, wave_zero]
  have h1 : X 1 = 1 := by simp [X, show chi 1 = 1 by decide]
  intro bad
  have erase : backX q w point = fun _ => 0 := by
    funext i
    rw [backX_formula hq, bad, mul_zero]
  have e : ft q w (backX q w point) 1 = 11 * (X 1 * ft q w point 1) :=
    ft_back hq w (fun t => X t * ft q w point t) 1
  rw [erase, unit, h1] at e
  norm_num [ft] at e

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short
end
