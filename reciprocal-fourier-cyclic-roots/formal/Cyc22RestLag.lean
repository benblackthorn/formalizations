module

public import Cyc22RestSharedZeros

/-! High moments with a genuine zero-index term. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming factorial_unit → factorial_live

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed
open IntegralJet
open Polynomial

attribute [local instance] primeFact

/-- Factorially weighted digit at the specified lag, zero before the lag. -/
@[expose] def lag (f : Digits) (j n r : ℕ) : F :=
  if r ≤ j then ((n-r).factorial : F) * f (j-r) (n-r) else 0

variable {U : Keys}

theorem power_lag (u : IntegralDual U) (w : Weights) {n j : ℕ}
    (hn : n < U.card+j) (ht : n ≤ 10) (hj : j ≤ 4) {r : ℕ} (hr : r ≤ n) :
    power u w (n+10-j) (n-r) = lag (pick u w) j n r := by
  unfold lag
  by_cases hh : r ≤ j
  · have he : n-r+10-(j-r) = n+10-j := by omega
    have hne := factorial_live (show n-r < 11 by omega)
    rw [ite_eq_left hh,pick,he,mul_comm,div_mul_cancel₀ _ hne]
  · rw [ite_eq_right hh,power_low u w _ (show n-r < U.card by omega),dial]
    exact ite_eq_right (by omega)

/-- Lag equations for the three-site digit array through level four. -/
@[expose] def ShortLaw (g : Digits) (y₂ y₃ : F) : Prop :=
  ∀ k j : ℕ, k < j → j ≤ 4 →
    lag g j (k+3) 0 + y₂*lag g j (k+3) 2 + y₃*lag g j (k+3) 3 = 0

/-- Lag equations for the six-site digit array through level four. -/
@[expose] def LongLaw (f : Digits) (x₁ x₂ x₃ x₄ x₅ x₆ : F) : Prop :=
  ∀ k j : ℕ, k < j → j ≤ 4 →
    lag f j (k+6) 0 + x₁*lag f j (k+6) 1 + x₂*lag f j (k+6) 2 +
    x₃*lag f j (k+6) 3 + x₄*lag f j (k+6) 4 + x₅*lag f j (k+6) 5 +
    x₆*lag f j (k+6) 6 = 0

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
