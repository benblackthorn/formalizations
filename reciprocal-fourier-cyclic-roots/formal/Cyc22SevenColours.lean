module

public import Cyc22SevenGauss

/-!
# The two normalized four-colour patterns

A factorization of (r−1)⁵−1, not a search over normalized colour sets.
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- First surviving minority colour when the holes are at +1 and −1. -/
@[expose] def plus : Finset F := {2, 4, 5, 6}

/-- Second surviving minority colour in exactly the same coordinates. -/
@[expose] def minus : Finset F := {5, 6, 7, 9}

/-- The minority sign is −1 and the other sign is +1. -/
@[expose] noncomputable def colourSign (E : Finset F) (r : F) : ℂ :=
  if r ∈ E then -1 else 1

/-- Lift the two nonzero field values with their signs, not as 1 and 10. -/
theorem ink_unit (r : F) (hr : r ≠ 0) : (ink r : ℂ) = 1 ∨ (ink r : ℂ) = -1 := by
  rcases fifth_sign r hr with he | he
  · left
    simp [ink, he]
  · right
    simp [ink, he, show (-1 : F) ≠ 1 by decide]

/-- Sign multiplication at the actual relative residue. -/
theorem ink_mul (x y : F) : (ink (x*y) : ℂ) = (ink x : ℂ) * (ink y : ℂ) := by
  by_cases hx : x = 0
  · subst x
    simp [ink]
  by_cases hy : y = 0
  · subst y
    simp [ink]
  rcases fifth_sign x hx with hx' | hx' <;> rcases fifth_sign y hy with hy' | hy' <;>
    simp [ink, mul_pow, hx', hy', show (-1 : F) ≠ 1 by decide]

/-- The fifth positive site in the factorization is exactly the second hole. -/
theorem plus_factor (r : F) :
    (r-1)^5 = 1 ↔ r ∈ plus ∨ r = -1 := by
  have he : (r-1)^5 - 1 = (r-2)*(r-4)*(r-5)*(r-6)*(r - -1) := by
    calc
      _ = (r-2)*(r-4)*(r-5)*(r-6)*(r - -1) + 11*(r^4 - 7*r^3 + 14*r^2 + 3*r - 22) := by
        ring
      _ = _ := by rw [show (11 : F) = 0 by decide, zero_mul, add_zero]
  rw [← sub_eq_zero, he]
  simp only [mul_eq_zero, sub_eq_zero, plus, Finset.mem_insert, Finset.mem_singleton, or_assoc]

/-- Only the original nine arguments enter this sign identity. -/
theorem plus_ink (r : F) (hp : r ≠ 1) (hm : r ≠ -1) :
    colourSign plus r = -(ink (r-1) : ℂ) := by
  by_cases h : r ∈ plus
  · have e := (plus_factor r).mpr (.inl h)
    simp [colourSign, h, ink, e]
  have hn : (r-1)^5 ≠ 1 := by
    intro he
    exact ((plus_factor r).mp he).elim h hm
  have he := (fifth_sign _ (sub_ne_zero.mpr hp)).resolve_left hn
  simp [colourSign, h, ink, he, show (-1 : F) ≠ 1 by decide]

/-- Reflection exchanges exactly the printed plus and minus sets. -/
theorem reflect_colour (r : F) : colourSign minus (-r) = colourSign plus r := by
  have neg (x : F) : -r = x ↔ r = -x := by
    constructor
    · intro e
      rw [← e, neg_neg]
    · intro e
      rw [e, neg_neg]
  have he : -r ∈ minus ↔ r ∈ plus := by
    simp only [minus, plus, Finset.mem_insert, Finset.mem_singleton, neg,
      show (-5 : F) = 6 by decide, show (-6 : F) = 5 by decide,
      show (-7 : F) = 4 by decide, show (-9 : F) = 2 by decide]
    simp only [or_comm, or_assoc]
  simp only [colourSign, he]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
