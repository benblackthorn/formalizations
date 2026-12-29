module

public import Cyc22PaleySixFieldTerms
public import Cyc22PaleySixFieldArcs
public import Cyc22PaleySixFieldQuintic
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

/-- Two unit representatives used as normalized steps. -/
@[expose] def normD : Keys := {1,-1}

theorem small_read (z d : F) : arcs z d normD = shorter z d := by
  simp [arcs,normD,shorter,sub_eq_add_neg]

theorem long_read (z d : F) : arcs z d Five.normC = longer z d := longer_read z d

theorem common (f : F → ℂ) {r : F} (hr : r ∈ normD) :
    evenScore f r = 0 ∧ oddScore f r = 0 := by
  simp only [normD,Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl
  · exact unit f
  · exact opposite f

theorem common_plus (f : F → ℂ) {r : F} (hr : r ∈ Five.normC) :
    evenScore f r + oddScore f r = 0 := by
  simp only [Five.normC,Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · exact origin f
  · rw [(unit f).1,(unit f).2,add_zero]
  · rw [(opposite f).1,(opposite f).2,add_zero]
  · exact third f
  · exact opposite_third f

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
