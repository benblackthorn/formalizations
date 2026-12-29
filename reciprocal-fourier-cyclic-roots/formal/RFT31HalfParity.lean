module

import RFT31CircleOrder
import RFT31RigidSigns
public import RFT31HalfOrbit

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

open CongruenceTorus AnchorSlot

variable {S : Finset Label} {u ω t c : ℂ} {r d p : ℕ}
variable {v : ℕ → ℂ} {x : Label → ℂ} {k h : Label}

/-- Sign given by the parity of the frequency label. -/
noncomputable abbrev parity (k : Label) : ℂ := if k.val % 2 = 0 then 1 else -1

theorem square (hw : IsPrimitiveRoot ω 26) : (ω ^ 13)^2 = 1 := by
  rw [← pow_mul]
  exact hw.pow_eq_one

open Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace renaming half_root → negative

theorem split_character (hw : IsPrimitiveRoot ω 26) (k : Label) :
    character ω k 13 = parity k := by
  rw [character_flip, character, show (13 : Label).val = 13 by decide,
    ← periodic (square hw), parity]
  by_cases e : k.val % 2 = 0
  · rw [ite_eq_left e, e, pow_zero]
  · rw [ite_eq_right e, show k.val % 2 = 1 by omega, pow_one, negative hw]

theorem fixed_middle (hw : IsPrimitiveRoot ω 26) (x : Label → ℂ) (j : ℕ) :
    transform (ω ^ expn j) x 13 = transform ω x 13 := by
  have h : (ω ^ expn j)^13 = ω^13 := by
    rw [pow_flip, stable (enlarged (square hw) (by decide : 2 ∣ 30))]
  simp only [transform, character, show (13 : Label).val = 13 by decide, h]

theorem missed (hw : IsPrimitiveRoot ω 26) (x : Label → ℂ) (k : Label) :
    transform (ω ^ expn 3) x k =
      if k.val % 2 = 0 then transform ω x 0 else transform ω x 13 := by
  have he : ω ^ expn 3 = ω ^ 13 := by
    rw [← periodic hw.pow_eq_one, show expn 3 % 26 = 13 by decide]
  rw [he]
  by_cases h : k.val % 2 = 0
  · have hh : (ω ^ 13) ^ k.val = 1 := by rw [← periodic (square hw), h, pow_zero]
    rw [ite_eq_left h]
    simp [transform, character, hh]
  · have hh : (ω ^ 13) ^ k.val = ω ^ 13 := by
      rw [← periodic (square hw), show k.val % 2 = 1 by omega, pow_one]
    rw [ite_eq_right h]
    simp only [transform, character, show (13 : Label).val = 13 by decide, hh]

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard
