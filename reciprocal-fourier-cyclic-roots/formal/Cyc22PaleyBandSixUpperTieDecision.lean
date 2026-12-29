module

import Cyc22PaleyBandSixUpperScalePair
public import Cyc22PaleyBandSixUpperTieCentre

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

namespace Tied

variable {M P N : Keys} {m a b c d u e v : F} {f g : Tape}

theorem nonzero (h : Profile P N u e v f) : u ≠ 0 := by
  intro hu
  subst u
  have hv := h.separate
  simp only [zero_mul,add_zero] at hv
  obtain ⟨p,n⟩ := centred h.sides
  simp only [plusLin,minusLin,mul_zero,sub_zero,add_zero] at p n
  have ha : v+tilt 0 e+(v-tilt 0 e) ≠ 0 := by
    rw [show v+tilt 0 e+(v-tilt 0 e) = 2*v by ring]
    exact mul_ne_zero (by decide) hv
  obtain ⟨eq,hp⟩ := equal_first p n ha
  have he : e = -1 := by
    apply mul_left_cancel₀ (by decide : (4:F) ≠ 0)
    calc
      _ = v+tilt 0 e-(v-tilt 0 e)+4*(-1) := by rw [tilt]; ring
      _ = _ := by rw [eq,sub_self,zero_add]
  obtain ⟨l,_,hl,_⟩ := Reduce.scale p hp
  apply Reduce.squares_ne (x := 2*l) (by decide : (2:F) ≠ 0)
  calc
    _ = 4*l^2 := by ring
    _ = e-3 := hl.symm
    _ = _ := by rw [he]; ring

theorem formula (u e v : F) :
    u*(v-3*u) - (u^2+4*(e^2+1)) =
      -u*v-3^2*(u^2+e) + ((e+3*u)+(e-3*u)-3^2)*(e-3^2) -
      (3*((e+3*u)-(e-3*u))-(v+3*(u^2+e))-(v-3*(u^2+e)))*u -
      2*(((e+3*u)+(e-3*u)-3^2)^2-
        ((e+3*u)*(e-3*u)+3*((v-3*(u^2+e))-(v+3*(u^2+e))))) := by
  refine Reduce.eleven (7*(u^2+1)) ?_
  ring

theorem forced (h : Profile P N u e v f) (hm : M.card = 5)
    (x : Quintic M m a b c d) (t : FiveLaw P N m a b c d f g) :
    u*(v-3*u) = u^2+4*(e^2+1) := by
  have ht := combined h.sides
  have h₃ : f 0 3 ≠ 0 := by
    rw [h.third]
    exact mul_ne_zero h.lead (nonzero h)
  have hm' := top_centre ht t h.lead
  have ha := cubic_zero ht t h₃
  subst m a
  obtain ⟨rfl,rfl,hd⟩ := pure hm x
  have hd' : d ≠ 0 := by
    intro e'
    rw [e',zero_pow (by decide : 2 ≠ 0)] at hd
    exact zero_ne_one hd
  have e' := fifth ht t hd'
  rw [h.base,h.second,h.third] at e'
  apply sub_eq_zero.mp
  rw [formula]
  apply mul_left_cancel₀ h.lead
  rw [mul_zero,← e']
  ring

end Tied

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
