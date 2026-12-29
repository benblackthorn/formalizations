module

public import Cyc22PaleyEightNoSpareRestricted

import Mathlib.Data.Fintype.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

variable {q : C22ProjectiveRoot} {T : Keys} {A S : Signal} {d : ℂ}

/-- Each selected column has one of its actual two signs. A key
with both signs may use the zero equation on the plus layer. -/
theorem row_equation {x : F}
    (h : ft q S x = 0 ∨ ft q S x = 2*ft q A x)
    (e : Combination q T (ft q S) (d * ft q A x)) :
    ∃ f : T → ℂ, (∀ j, IntegralAt q (f j) 0) ∧
      d * ft q S x = 2 * ∑ j : T, f j * ft q S j := by
  rcases h with h | h
  · exact ⟨fun _ => 0,fun _ => integral_zero q,by simp [h]⟩
  obtain ⟨f,hf,hv⟩ := e
  exact ⟨f,hf,by rw [← hv,h]; ring⟩

theorem system {E : Keys} (ht : T.card = 8) (hd : IntegralAt q d 0)
    (ha : Within E A) (he : ∀ u ∈ E, S u = A u)
    (k : ∀ t, Combination q T (ft q S) (d * ft q S t))
    (w : ∀ t ∈ T, ft q S t = 0 ∨ ft q S t = 2*ft q A t)
    (hv : (fun t : T => ft q S t) ≠ 0) :
    Coupled q ((11*d)^8) 0 := by
  have h (i : T) := row_equation (w i i.property) (linear_layer ha he k i)
  let f : T → T → ℂ := fun i => (h i).choose
  have hf : ∀ i j, IntegralAt q (f i j) 0 := fun i => (h i).choose_spec.1
  have hu : IntegralAt q 11 11 := by simpa using integral_int q 11
  exact even_determinant (by rw [Fintype.card_coe,ht]) (hu.massTrail hd)
    _ hv f hf (fun i => (h i).choose_spec.2)

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
