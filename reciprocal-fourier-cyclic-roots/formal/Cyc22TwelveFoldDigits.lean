module

public import Cyc22TwelveCharacter

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace Fold

/-- Integer representative of the quadratic character modulo eleven. -/
@[expose] def digit (x : K) : ℤ :=
  if x^5 = 1 then 1 else if x^5 = -1 then -1 else 0

theorem digit_reduce (x : K) : (digit x : K) = x^5 := by
  by_cases hx : x = 0
  · subst x
    simp [digit,show (0 : K) ≠ -1 by decide]
  rcases fifth hx with h | h
  · simp [digit,h]
  · simp [digit,h,show (-1 : K) ≠ 1 by decide]

theorem digit_complex (x : K) : algebraMap ℚ ℂ (digit x : ℚ) = chi x := by
  unfold digit chi up
  split_ifs <;> simp

theorem digit_power {x y : K} (h : (digit x : ℚ) = (digit y : ℚ)) : x^5 = y^5 := by
  have he : digit x = digit y := by exact_mod_cast h
  rw [← digit_reduce,← digit_reduce,he]

end Fold

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
