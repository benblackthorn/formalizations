module

public import ConductorDescent.Applications.MiddleSolve
import ConductorDescent.Applications.DigitLast

/-!
# The final pivot rules out a solution

A pivot in the last column leaves a single nonzero
coefficient. The appended coordinate of a solution would
have to vanish.
-/

public section

namespace ConductorDescent.MiddleMasks

open Motion DigitCheck

theorem rejected {M A : ℕ → Bool} {X P Q : ResidueWord} {k r : ℕ}
    (h : Input M A X P Q) (hk : Solo.count M 29 = k)
    (hr : Solo.count A 29 = r) (hc : check M k r = true) : False := by
  obtain ⟨p, hp, hx, hs⟩ := h.choice hk hr
  rw [check, beq_iff_eq] at hc
  have hn := (h.solve hk hp hx hs).no_final hp (by simp [unknown])
  rw [hc, mask_bit hp] at hn
  contradiction

end ConductorDescent.MiddleMasks
