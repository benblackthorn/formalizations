module

public import Cyc22PaleyBandSixUpperRadiusScale
public import Cyc22PaleySixFieldLift
import Mathlib.Algebra.BigOperators.Ring.Finset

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

namespace Reduce

variable {P N : Keys} {l m a b c : F} {f g : Tape}

theorem stretch_eval (hl : l ≠ 0) (f : Tape) (j : ℕ) (x : F) :
    evaluation (stretch l f) j (0+x*l⁻¹) = (l^(j+3))⁻¹ * evaluation f j x := by
  rw [evaluation,evaluation,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro n _
  have e : l*(0+x*l⁻¹) = x := by rw [zero_add,mul_left_comm,mul_inv_cancel₀ hl,mul_one]
  calc
    _ = (l^(j+3))⁻¹ * (f j n * (l*(0+x*l⁻¹))^n) := by
      rw [stretch,dilation,div_eq_mul_inv,mul_pow]
      ring
    _ = _ := by rw [e]

theorem scale_columns (hl : l ≠ 0) (t : FourLaw P N m a b c f g) :
    FourLaw (arcs 0 l⁻¹ P) (arcs 0 l⁻¹ N) m a b c (stretch l f) (stretch l g) := by
  refine ⟨stretch_four hl t.x,stretch_two hl t.y,⟨?_,?_⟩⟩
  · intro j hj x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    rw [stretch_eval hl,stretch_eval hl,← mul_add,t.eqs.plus j hj v hv,mul_zero]
  · intro j hj x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    rw [stretch_eval hl,stretch_eval hl,← mul_sub,t.eqs.minus j hj v hv,mul_zero]

theorem scale_opposite (hl : l ≠ 0) (t : FourLaw (X (-3*l) l) (Y (-3*l) l) m a b c f g) :
    FourLaw (X (-3) 1) (Y (-3) 1) m a b c (stretch l f) (stretch l g) := by
  have e := scale_columns hl t
  rw [lift_X,lift_Y,zero_add,mul_assoc,mul_inv_cancel₀ hl,mul_one] at e
  exact e

end Reduce

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
