module

import Cyc22SquarePrimeCut
import RFT41C14Select
public import Cyc22EraseFourReflection

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming split_zero → double_zero
open RF.T41.Fourteen.Newton renaming opp → other

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi Sound Recover

variable {q : ℂ} {r k : Bool} {w : MapKey} {p : LayerPair} {f : G → ℂ}

/-- In the minus chart the physical narrow mask uses the swapped pair.
No conjugation is applied to the left null vector. -/
theorem minus_slot (hq : IsPrimitiveRoot q 22)
    (h : Null q (put k p.swap) (wider r false w) f) :
    let a := rowPart k w f r
    let b := rowPart k w f (!r)
    Slot q w p (reflectFt q w (fun x => b x-a x))
      (reflectFt q w (fun x => a x+b x)) := by
  let a := rowPart k w f r
  let b := rowPart k w f (!r)
  have rep : rows r k w a b = f := row_inverse r k w f
  change Slot q w p (reflectFt q w (fun x => b x-a x))
      (reflectFt q w (fun x => a x+b x))
  refine ⟨?_, ?_, ?_, ?_, reflect_equal hq h⟩
  · rintro ⟨hy,hz⟩
    have zero (x : F) : a x = 0 ∧ b x = 0 := by
      have t : b x - a x = 0 := reflect_inj_zero hq hy x
      have d : a x + b x = 0 := reflect_inj_zero hq hz x
      exact double_zero d (sub_eq_zero.mpr (sub_eq_zero.mp t).symm)
    apply h.active
    rw [← rep]
    funext i
    simp [rows, fun x => (zero x).1, fun x => (zero x).2]
  · intro i hi
    have e := h.ann _ ((short_at k p.swap i).mpr hi)
    erw [← rep, rows_at hq, ite_eq_right (other k)] at e
    have d : ft q w a (fld i) - ft q w b (fld i) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (val_ne hq _))).resolve_left
        (sign_ne r true)
    rw [reflectFt, ft_sub, sub_eq_zero.mp d, sub_self, mul_zero]
  · intro i hi
    have e := h.ann _ ((long_at k p.swap i).mpr hi)
    erw [← rep, rows_at hq, ite_eq_left rfl] at e
    have d : ft q w a (fld i) + ft q w b (fld i) = 0 :=
      (mul_eq_zero.mp e).resolve_left (val_ne hq _)
    rw [reflectFt, ft_sum, d, mul_zero]
  · have m := minus_rows h 1
    have t : a 1 = 0 := m.1 (by decide)
    have u : b 1 = 0 := m.2 (by decide)
    rw [reflect_ft hq, sub_zero, t, u, add_zero, mul_zero]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short
end
