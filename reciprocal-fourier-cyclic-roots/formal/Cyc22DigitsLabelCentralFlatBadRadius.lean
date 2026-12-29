module

public import Cyc22DigitsLabelCentralFlatReflectTransfer
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Three exceptional occupancy choices and their reflections
pass the weight test but fail the actual collision criterion. -/
abbrev barredSquare : Keys := {4,2,10,9}
/-- Four offsets excluded in the endpoint calculation. -/
abbrev barredEnd : Keys := {4,3,9,7}
/-- Four offsets excluded in the unit calculation. -/
abbrev barredUnit : Keys := {2,3,9,6}

theorem charges_four {a b c d : F} (ha : a ∉ ({b,c,d} : Keys))
    (hb : b ∉ ({c,d} : Keys)) (hc : c ≠ d) (f : F → F) :
    (∑ i ∈ ({a,b,c,d} : Keys), f i) = f a + (f b + (f c + f d)) := by
  rw [Finset.sum_insert ha,Finset.sum_insert hb,Finset.sum_pair hc]

theorem bad_square : ¬HasPair barredSquare := by
  rintro ⟨s,t,h⟩
  have hf := charges_four (a := 4) (b := 2) (c := 10) (d := 9)
    (by decide) (by decide) (by decide)
  have he : turn barredSquare = 5 := by
    rw [turn,barredSquare,hf]
    decide
  have hk : spread barredSquare = 1 := by
    rw [spread,barredSquare,hf]
    decide
  have hn : turn barredSquare ≠ 0 := by rw [he]; decide
  have ht := h.radius hn
  rw [he,hk] at ht
  have hu : offset s ^ 2 = 8 := by
    apply mul_right_cancel₀ (by decide : (1 : F)+5 ≠ 0)
    rw [ht]
    decide
  have hs := h.square_class hn
  rw [hu] at hs
  exact (by decide : ((8 : F)^5) ≠ 1) hs

theorem bad_end : ¬HasPair barredEnd := by
  rintro ⟨s,t,h⟩
  have hf := charges_four (a := 4) (b := 3) (c := 9) (d := 7)
    (by decide) (by decide) (by decide)
  have he : turn barredEnd = 7 := by
    rw [turn,barredEnd,hf]
    decide
  have hk : spread barredEnd = 0 := by
    rw [spread,barredEnd,hf]
    decide
  have hn : turn barredEnd ≠ 0 := by rw [he]; decide
  have ht := h.radius hn
  rw [hk,zero_add,sub_zero] at ht
  exact h.not_unit (mul_right_cancel₀ hn (ht.trans (one_mul _).symm))

theorem bad_unit : ¬HasPair barredUnit := by
  rintro ⟨s,t,h⟩
  have hf := charges_four (a := 2) (b := 3) (c := 9) (d := 6)
    (by decide) (by decide) (by decide)
  have he : turn barredUnit = 3 := by
    rw [turn,barredUnit,hf]
    decide
  have hk : spread barredUnit = 8 := by
    rw [spread,barredUnit,hf]
    decide
  have hn : turn barredUnit ≠ 0 := by rw [he]; decide
  apply h.radius_unit hn
  rw [he,hk]
  decide

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
