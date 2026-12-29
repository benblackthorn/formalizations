module

public import Cyc22DigitsLabelCentralFlatJetDelay
import Mathlib.Tactic.IntervalCases

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Cube of the argument outside the negative fifth-power level and zero on it. -/
abbrev possible (x : F) : F := if x^5 = -1 then 0 else x^3

theorem possible_read {x a : F} (h : Shape x a) :
    a^2 = possible x := by
  by_cases he : a = 0
  · rw [possible,ite_eq_left (h.2.1.mp he),he]; decide
  rw [possible,ite_eq_right (mt h.2.1.mpr he),h.2.2 he]

/-- Square the cubic sum once and remove the mixed term.
The resulting polynomial condition is only necessary. -/
abbrev delayTest (x : F) : Prop :=
  x ≠ 0 ∧ 6-x ≠ 0 ∧
  ((6-x-x)^2-possible x-possible (6-x))^2 = 4*possible x*possible (6-x)

theorem delay_single (x : F) : delayTest x → x = 3 := by
  have hl := ZMod.val_lt x
  rw [← ZMod.natCast_zmod_val x]
  generalize x.val = n at hl ⊢
  interval_cases n <;> decide

theorem delay_unique {x y a b : F} (hx : Shape x a) (hy : Shape y b)
    (hq : x+y = 6) (hu : a+b = y-x) : x = 3 ∧ y = 3 ∧ b = -a ∧ (a = 4 ∨ a = -4) := by
  have h₀ : 6-x = y := by rw [← hq]; ring
  have hz : delayTest x := by
    rw [delayTest,h₀,← hu,← possible_read hx,← possible_read hy]
    exact ⟨hx.1,hy.1,by ring⟩
  have h₁ := delay_single x hz
  have h₂ : y = 3 := by rw [← h₀,h₁]; decide
  rw [h₁,h₂,sub_self] at hu
  have hs : a^2 = 4^2 := by rw [possible_read hx,h₁]; decide
  have he : (a-4)*(a+4) = 0 := by
    rw [show (a-4)*(a+4) = a^2-4^2 by ring,hs,sub_self]
  exact ⟨h₁,h₂,eq_neg_of_add_eq_zero_right hu,
    (mul_eq_zero.mp he).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left⟩

theorem delay_choice {y t : Labels} (hy : Clean y) (ht : Clean t)
    (h : PinJets (sixOf delayed) y t) (hm : mean t = 1) :
    sqr y = 3 ∧ sqr t = 3 ∧ cub t = -cub y ∧ (cub y = 4 ∨ cub y = -4) :=
  delay_unique (shape hy) (shape ht) (delay_read h hm).1 (delay_read h hm).2

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
