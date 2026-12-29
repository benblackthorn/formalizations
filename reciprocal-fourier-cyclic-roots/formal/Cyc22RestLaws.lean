module

public import Cyc22RestLag

/-! The true monic cubic and sextic give both recurrences. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed
open IntegralJet
open Polynomial

attribute [local instance] primeFact

variable {U V : Keys}

theorem derive_short (v : IntegralDual V) (g : Weights) (hv : V.card = 3)
    {y₂ y₃ : F} (he : ∀ z ∈ V, z^3 = 0*z^2-y₂*z+(-y₃)) :
    ShortLaw (pick v g) y₂ y₃ := by
  intro k j hk hj
  have hz := small_power v g 0 y₂ (-y₃) he (k+3+10-j) k
  have ht (r : ℕ) (hr : r ≤ 3) :=
    power_lag v g (n := k+3) (j := j) (by omega) (by omega) hj (r := r) (by omega)
  rw [← ht 0 (by decide),← ht 2 (by decide),← ht 3 (by decide)]
  change power v g (k+3+10-j) (k+3) + y₂*power v g (k+3+10-j) (k+1) +
    y₃*power v g (k+3+10-j) k = 0
  rw [hz]
  ring

theorem derive_long (u : IntegralDual U) (f : Weights) (hu : U.card = 6)
    {x₁ x₂ x₃ x₄ x₅ x₆ : F}
    (he : ∀ z ∈ U, z^6 = -x₁*z^5-x₂*z^4+(-x₃)*z^3-x₄*z^2+(-x₅)*z-x₆) :
    LongLaw (pick u f) x₁ x₂ x₃ x₄ x₅ x₆ := by
  intro k j hk hj
  have hz := large_power u f (-x₁) x₂ (-x₃) x₄ (-x₅) x₆ he (k+6+10-j) k
  have ht (r : ℕ) (hr : r ≤ 6) :=
    power_lag u f (n := k+6) (j := j) (by omega) (by omega) hj (r := r) (by omega)
  rw [← ht 0 (by decide),← ht 1 (by decide),← ht 2 (by decide),← ht 3 (by decide),
    ← ht 4 (by decide),← ht 5 (by decide),← ht 6 (by decide)]
  change power u f (k+6+10-j) (k+6) + x₁*power u f (k+6+10-j) (k+5) +
    x₂*power u f (k+6+10-j) (k+4) + x₃*power u f (k+6+10-j) (k+3) +
    x₄*power u f (k+6+10-j) (k+2) + x₅*power u f (k+6+10-j) (k+1) +
    x₆*power u f (k+6+10-j) k = 0
  rw [hz]
  ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
