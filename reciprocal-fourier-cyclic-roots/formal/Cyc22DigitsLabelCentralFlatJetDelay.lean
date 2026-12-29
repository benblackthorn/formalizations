module

public import Cyc22DigitsLabelCentralFlatJetScalar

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

/-- This exceptional drift is not one of the two Paley signs.
Its first two coefficients vanish independently of the means. -/
theorem delay_rates :
    let m := sixOf delayed
    m.w = 0 ∧ m.s = 0 ∧ m.qL = 4 ∧ m.qR = 4 ∧ m.uL = 8 ∧ m.uR = 3 ∧
    m.rL = 7 ∧ m.rR = 9 ∧ m.b2 = 8 ∧ m.b3 = 4 := by decide

variable {y t : Labels}

theorem delay_centre (hy : Clean y) (ht : Clean t) (h : PinJets (sixOf delayed) y t)
    (hm : mean t = 0) : False := by
  obtain ⟨_,_,h₁,h₂,h₃,h₄,_⟩ := delay_rates
  obtain ⟨hq,hu⟩ := centred_read h hm
  rw [h₁,h₂,← mul_add] at hq
  rw [h₃,h₄] at hu
  apply opposite hy ht ((mul_eq_zero.mp hq).resolve_left (by decide))
  constructor
  · intro h'
    rw [h',mul_zero] at hu
    exact (mul_eq_zero.mp hu.symm).resolve_left (by decide)
  intro h'
  rw [h',mul_zero] at hu
  exact (mul_eq_zero.mp hu).resolve_left (by decide)

theorem delay_square {X Y : F} (h : 8*(1 : F)^2*8+4*X+4*Y = 0) : X+Y = 6 := by
  apply mul_left_cancel₀ (by decide : (4 : F) ≠ 0)
  have he : 8*(1 : F)^2*8+4*(X+Y) = 8*1^2*8+4*6 := by
    rw [mul_add,← add_assoc,h]; decide
  exact add_left_cancel he

theorem delay_cube {X Y A B : F} (hq : X+Y = 6)
    (h : -40*(1 : F)^3*4-15*1*(7*X+9*Y)+6*(8*A-3*B) = 0) : A+B = Y-X := by
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (by decide : (4 : F) ≠ 0)
  have hu : (5 : F)+(X+Y) = 0 := by rw [hq]; decide
  calc
    _ = 5+(X+Y)+4*(A+B-(Y-X)) := by rw [hu,zero_add]
    _ = 5+5*X+(1-4)*Y+4*A+4*B := by ring
    _ = -40*1^3*4+(-15*1*7)*X+(-15*1*9)*Y+(6*8)*A+(-(6*3))*B := by
      rw [show (-40 : F)*1^3*4 = 5 by decide,show (-15 : F)*1*7 = 5 by decide,
        show (-15 : F)*1*9 = 1-4 by decide,show (6 : F)*8 = 4 by decide,
        show -((6 : F)*3) = 4 by decide]
    _ = -40*1^3*4-15*1*(7*X+9*Y)+6*(8*A-3*B) := by ring
    _ = _ := by rw [h,mul_zero]

theorem delay_read (h : PinJets (sixOf delayed) y t) (hm : mean t = 1) :
    sqr y + sqr t = 6 ∧ cub y + cub t = sqr t - sqr y := by
  obtain ⟨_,_,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := delay_rates
  have hq := h.second
  have hu := h.third
  rw [hm,h₇,h₁,h₂] at hq
  rw [hm,h₈,h₅,h₆,h₃,h₄] at hu
  exact ⟨delay_square hq,delay_cube (delay_square hq) hu⟩

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
