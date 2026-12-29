module

public import Cyc22DigitsLabelCentralFlatFibres

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal}

theorem twin_first {y z h : F} {u v : ℂ} (hyz : y ≠ z) (hu : u ≠ 0) :
    synth q (twin q h y z u v) y ≠ 0 := by
  intro he
  have hh := twin_signal q h y y z u v
  rw [he,zero_mul,ite_eq_left rfl,ite_eq_right hyz.symm,zero_mul,add_zero] at hh
  exact mul_ne_zero (by norm_num : (11 : ℂ) ≠ 0) hu hh.symm

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
