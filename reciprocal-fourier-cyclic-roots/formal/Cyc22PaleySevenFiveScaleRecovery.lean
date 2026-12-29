module

import Cyc22DigitsLabelCentralFlatFifth
public import Cyc22PaleySevenFiveMarks

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

theorem recover_center (c : Bool) (z : F) {l : F} (hl : l ≠ 0) :
    (∑ x ∈ red c z l, x) = 4*z := by
  rw [red_sum c z hl (fun x => x)]
  cases c <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> ring

/-- Choice of negative eighteen or forty-two as a sign-dependent factor. -/
abbrev signedFactor (c : Bool) : F := if c then -18 else 42

theorem center_third (c : Bool) (z : F) {l : F} (hl : l ≠ 0) :
    (∑ x ∈ red c z l, (x-z)^3) = signedFactor c * l^3 := by
  rw [red_sum c z hl (fun x => (x-z)^3)]
  cases c <;> simp only [signedFactor,Bool.false_eq_true,ite_true,ite_false] <;> ring

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold
  renaming undo_cube → undo_third

/-- After the double-site test fixes the column family, even
the sign of the scale is recovered from the positive layer. -/
theorem recover_scale {c : Bool} {z w l m : F} (hl : l ≠ 0) (hm : m ≠ 0)
    (e : red c z l = red c w m) : z = w ∧ l = m := by
  have a := recover_center c z hl
  rw [e,recover_center c w hm] at a
  have hw : w = z := mul_left_cancel₀ (by decide : (4:F) ≠ 0) a
  subst w
  have s := center_third c z hl
  rw [e,center_third c z hm] at s
  have hu : signedFactor c ≠ 0 := by cases c <;> decide
  have t : l^3 = m^3 := (mul_left_cancel₀ hu s).symm
  exact ⟨rfl,(undo_third l).symm.trans ((congrArg (fun x : F => x^7) t).trans (undo_third m))⟩

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
