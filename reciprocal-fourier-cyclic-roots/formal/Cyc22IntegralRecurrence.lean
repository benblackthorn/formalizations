module

public import Cyc22IntegralPowers

/-! One earlier Taylor order for each drop in exponent, including the disappearing zeroth mode. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open Polynomial

/-- Recurrence for the small block through the fourth digit level. -/
@[expose] def SmallLaw (g : Digits) (L E J : F) : Prop :=
  ∀ k j : ℕ, k < j → j ≤ 4 →
    prior g j (k + 3) 0 = L * prior g j (k + 3) 1 -
      E * prior g j (k + 3) 2 + J * prior g j (k + 3) 3

/-- Recurrence for the large block through the fourth digit level. -/
@[expose] def LargeLaw (f : Digits) (H u v w A B : F) : Prop :=
  ∀ k j : ℕ, k < j → j ≤ 4 →
    prior f j (k + 6) 0 = H * prior f j (k + 6) 1 -
      u * prior f j (k + 6) 2 + v * prior f j (k + 6) 3 -
      w * prior f j (k + 6) 4 + A * prior f j (k + 6) 5 -
      B * prior f j (k + 6) 6

variable {U V : Keys}

theorem small_law (v : IntegralDual V) (b : Weights) (hb : b 0 = 0)
    (hv : V.card = 3) {L E J : F}
    (he : ∀ x ∈ V, x ^ 3 = L * x ^ 2 - E * x + J) :
    SmallLaw (digits v b) L E J := by
  intro k j hk hj
  have ht := power_prior v b hb (by omega) (by omega : k + 3 < V.card + j) (by omega) hj
  rw [← ht 0, ← ht 1, ← ht 2, ← ht 3]
  exact small_power v b L E J he (k + 3 + 10 - j) k

theorem large_law (u : IntegralDual U) (a : Weights) (ha : a 0 = 0)
    (hu : U.card = 6) {H u₂ v w A B : F}
    (he : ∀ x ∈ U, x ^ 6 = H * x ^ 5 - u₂ * x ^ 4 + v * x ^ 3 -
      w * x ^ 2 + A * x - B) :
    LargeLaw (digits u a) H u₂ v w A B := by
  intro k j hk hj
  have ht := power_prior u a ha (by omega) (by omega : k + 6 < U.card + j) (by omega) hj
  rw [← ht 0, ← ht 1, ← ht 2, ← ht 3, ← ht 4, ← ht 5, ← ht 6]
  exact large_power u a H u₂ v w A B he (k + 6 + 10 - j) k

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
