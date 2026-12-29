module

public import Cyc22PaleyBandSixUpperJet
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Ring.GeomSum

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

theorem inverse_at_zero {h : Jet} (hh : h.coeff 0 ≠ 0) :
    ∃ t : Jet, Ten (1-t*h) := by
  let k : Jet := Polynomial.C (h.coeff 0)⁻¹
  let z := 1-k*h
  have hz : Polynomial.X ∣ z := by
    apply Polynomial.X_dvd_iff.mpr
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [z,k,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_mul,
      Polynomial.eval_C,← Polynomial.coeff_zero_eq_eval_zero h,inv_mul_cancel₀ hh,sub_self]
  let r := ∑ i ∈ Finset.range 10, z^i
  have e : r*(k*h) = 1-z^10 := by
    have f := geom_sum_mul_neg z 10
    rw [show 1-z=k*h from sub_sub_cancel 1 _] at f
    exact f
  refine ⟨r*k,?_⟩
  rw [mul_assoc,e,sub_sub_cancel]
  exact pow_dvd_pow_of_dvd hz 10

variable {M L P N : Keys} {u : IntegralDual M} {v : IntegralDual L}
variable {a b c d e h : Jet}

theorem monic_four (w : FourJet u v P N a b c h d e) :
    ∃ a b c d e, FourJet u v P N a b c 1 d e := by
  obtain ⟨t,hi⟩ := inverse_at_zero w.unit
  refine ⟨t*a,t*b,t*c,t*d,t*e,by simp,?_,?_⟩
  · intro x hx
    have f := dvd_add (dvd_mul_of_dvd_right (w.plus x hx) t)
      (dvd_mul_of_dvd_right hi (normalRow u 3 x))
    exact transport f (by ring)
  · intro x hx
    have f := dvd_add (dvd_mul_of_dvd_right (w.minus x hx) t)
      (dvd_mul_of_dvd_right hi (normalRow u 3 x))
    exact transport f (by ring)

theorem monic_five (w : FiveJet u v P N a b c d e h) :
    ∃ a b c d e, FiveJet u v P N a b c d e 1 := by
  obtain ⟨t,hi⟩ := inverse_at_zero w.unit
  refine ⟨t*a,t*b,t*c,t*d,t*e,by simp,?_,?_⟩
  · intro x hx
    have f := dvd_add (dvd_mul_of_dvd_right (w.plus x hx) t)
      (dvd_mul_of_dvd_right hi (normalRow v 0 x))
    exact transport f (by ring)
  · intro x hx
    have f := dvd_sub (dvd_mul_of_dvd_right (w.minus x hx) t)
      (dvd_mul_of_dvd_right hi (normalRow v 0 x))
    exact transport f (by ring)

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
