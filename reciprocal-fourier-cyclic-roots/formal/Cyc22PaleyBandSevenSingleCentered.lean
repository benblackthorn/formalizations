module

import Cyc22RestNonsquare
public import Cyc22PaleyBandSevenSingleNormalize

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble
  renaming tenth_power → tenth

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

open SixField

/-- If the third elementary coefficient vanishes, the coefficient at
degree three of the complementary product forces the second to vanish. -/
theorem central_second {r : Five} (hs : r.keys.card = 5) (hz : 0 ∉ r.keys)
    (h₁ : r.sym1 id = 0) (h₃ : r.sym3 id = 0) : r.sym2 id = 0 := by
  let d := r.sym2 id
  let b := r.sym4 id
  let c := r.sym5 id
  have h (x : F) (hx : x ∈ r.keys) : x^5+d*x^3+b*x-c = 0 := by
    have hv := (r.field_zero x).mpr hx
    rw [Five.via,h₁,h₃,zero_mul,zero_mul,sub_zero,sub_zero] at hv
    exact hv
  obtain ⟨_,hd,_,_,hc⟩ := quartic_zero hs (d^3-2*d*b) (2*d*c)
    (b*(d^2-b)) (c*(2*b-d^2)) (1-c^2) (by
      intro x hx
      have hn : x ≠ 0 := fun he => hz (he ▸ hx)
      linear_combination (x^5-d*x^3+(d^2-b)*x+c)*h x hx - tenth hn)
  have hc' : c ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 2 ≠ 0),sub_zero] at hc
    exact one_ne_zero hc
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hc')).resolve_left (by decide)

/-- Either of the two vanishing coefficients at a centered row forces
all five labels to have the same fifth power. -/
theorem central {r : Five} (hs : r.keys.card = 5) (hz : 0 ∉ r.keys)
    (h₁ : r.sym1 id = 0) (h₂ : r.sym2 id = 0 ∨ r.sym3 id = 0) :
    (r.sym5 id)^2 = 1 ∧ ∀ x : F, x ∈ r.keys ↔ x^5 = r.sym5 id := by
  have h₂' := h₂.elim id (central_second hs hz h₁)
  let a := r.sym3 id
  let b := r.sym4 id
  let c := r.sym5 id
  have h (x : F) : r.via id x = x^5-a*x^2+b*x-c := by
    rw [Five.via,h₁,h₂',zero_mul,zero_mul,sub_zero,add_zero]
  obtain ⟨ha,_,hb,_,hc⟩ := quartic_zero hs (-(a^2)) (2*a*b)
    (-(b^2+2*a*c)) (2*b*c) (1-c^2) (by
      intro x hx
      have hn : x ≠ 0 := fun he => hz (he ▸ hx)
      have hp := (h x).symm.trans ((r.field_zero x).mpr hx)
      linear_combination (x^5+a*x^2-b*x+c)*hp - tenth hn)
  have ha' : a = 0 := by
    have hf := neg_eq_zero.mp ha
    rw [pow_two] at hf
    exact (mul_eq_zero.mp hf).elim id id
  have hb' : b = 0 := by
    rw [ha',mul_zero,zero_mul,add_zero] at hb
    have hf := neg_eq_zero.mp hb
    rw [pow_two] at hf
    exact (mul_eq_zero.mp hf).elim id id
  refine ⟨(sub_eq_zero.mp hc).symm,fun x => ?_⟩
  rw [← r.field_zero,h,ha',hb',zero_mul,zero_mul,sub_zero,add_zero,sub_eq_zero]

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
