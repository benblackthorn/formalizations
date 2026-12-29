module

public import Cyc22DigitsLabelCentralFlatStencilBin
import Mathlib.Data.ZMod.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

theorem no_repeated_end {C : Keys} (hc : (0 : F) ∉ C) {x : F} (hx : x ≠ 1) :
    stencil C 1 ≠ stencil C x := by
  intro he
  by_cases hx' : x = 0
  · rw [hx'] at he
    exact no_repeated_start hc one_ne_zero he.symm
  have h := congrFun he 0
  rw [(ends_distinct hc).2,interior ⟨hx',hx⟩] at h
  omega

theorem ordinary_marks {C : Keys} (hc : (0 : F) ∉ C) {x t : F} (h : x ≠ t)
    (he : stencil C x = stencil C t) : Ordinary x := by
  constructor
  · intro e
    subst x
    exact no_repeated_start hc h.symm he
  · intro e
    subst x
    exact no_repeated_end hc h.symm he

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
