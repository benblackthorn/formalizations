module

public import Cyc22IntegralTest

/-! Coefficient tests on the original set E, not samples at distinguished labels. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open IntegralJet

attribute [local instance] primeFact

/-- Sequence of four coefficients continued by its final value. -/
@[expose] def coeffs (a b c d : F) : ℕ → F
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

theorem test_four {E : Keys} (he : E.card = 4) (a b c d : F)
    (h : ∀ x ∈ E, a + b*x + c*x^2 + d*x^3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have v (x : F) (hx : x ∈ E) : view (coeffs a b c d) 4 x = 0 := by
    rw [view,Finset.sum_range_succ,Finset.sum_range_succ,
      Finset.sum_range_succ,Finset.sum_range_succ]
    simpa [coeffs] using h x hx
  have g := test (coeffs a b c d) (show 4 ≤ E.card by omega) v
  exact ⟨g 0 (by decide),g 1 (by decide),g 2 (by decide),g 3 (by decide)⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
