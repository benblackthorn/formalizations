module

public import Cyc22PaleyBandSevenSingleProduct

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

namespace Edges

variable {a b c : F}

theorem separation (e : Edges a b c) : b-a ≠ 0 := by
  intro h
  have hbc : b-c = 0 := by
    have ht := e.three
    rw [h,mul_zero,zero_sub] at ht
    exact neg_eq_zero.mp ht
  have hw : a-2*b+c = 0 := by linear_combination -h - hbc
  have hk := e.top
  rw [hw,mul_zero,sub_zero] at hk
  exact one_ne_zero hk

theorem first_value (e : Edges a b c) : b-a = 2*(2*a-1)*(a-1) := by
  apply mul_left_cancel₀ e.separation
  linear_combination -e.two - (2*a-1)*e.three

theorem separate_one (e : Edges a b c) : a-1 ≠ 0 := by
  intro h
  exact e.separation (e.first_value.trans (by rw [h,mul_zero]))

/-- Cubic edge polynomial with leading coefficient sixteen. -/
@[expose] def leftPoly (u : F) := 16*u^3+3*u^2-3*u-1
/-- Quartic edge polynomial with leading coefficient sixty-four. -/
@[expose] def rightPoly (u : F) := 64*u^4+64*u^3+28*u^2+7*u+1

theorem reduced (e : Edges a b c) {u : F} (hu : a-1 = u) :
    leftPoly u = 0 ∧ rightPoly u = 0 := by
  have hv : u ≠ 0 := hu ▸ e.separate_one
  have hb : b = 1+3*u+4*u^2 := by
    rw [← hu]
    linear_combination e.first_value
  have hd : b-c = 4*(2*u+1)*u^2 := by
    rw [← hu]
    linear_combination 2*(a-1)*e.first_value - e.three
  have ha : a = u+1 := by linear_combination hu
  have hl := e.four
  have hr := e.one
  rw [hd,ha,hb] at hl hr
  constructor
  · unfold leftPoly
    linear_combination hl
  · apply mul_left_cancel₀ hv
    unfold rightPoly
    linear_combination -hr

theorem value (e : Edges a b c) : a = 0 ∧ b = 2 ∧ c = 6 := by
  obtain ⟨hl,hr⟩ := e.reduced (u := a-1) rfl
  unfold leftPoly at hl
  unfold rightPoly at hr
  have ha : a = 0 := by
    apply mul_left_cancel₀ (show (7 : F) ≠ 0 by decide)
    have char11 : (11 : F) = 0 := by decide
    linear_combination hr - (4*(a-1)+6)*hl +
      (4*(a-1)^3-2*(a-1)^2-2*(a-1))*char11
  have hb : b = 2 := by
    have h := e.first_value
    rw [ha,sub_zero] at h
    exact h.trans (by decide)
  refine ⟨ha,hb,?_⟩
  have hc : c = b - 2*(a-1)*(b-a) := by linear_combination e.three
  rw [hc,ha,hb]
  decide

end Edges

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
