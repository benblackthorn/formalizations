module

public import ConductorDescent.Interval.AssemblyConclusion
import ConductorDescent.Interval.StrictSeven
import ConductorDescent.Interval.Upper.Descent
import ConductorDescent.Interval.FortyNineEndpoint

/-!
# The interval from seven on

For least prime seven we use the comparison of alphabets of orders
49 and 7 at the last site count. Larger primes use the general bound.
-/

public section

namespace ConductorDescent.Interval

universe u

variable {k p : ℕ} {G : Type u} [Group G] [Fintype G]

theorem from_seven (hk : 1 < k) (ko : Odd k) (least : p = k.minFac)
    (n : 1 < Fintype.card G) (hi : Fintype.card G ≤ 4 * p - 1)
    (ft : FeitThompson G) (seven : 7 ≤ p) :
    (legendrePairs k G).Nonempty → Assembly.Result k p G := by
  by_cases lo : 11 ≤ p
  · exact Upper.descent ⟨hk, least, lo, n, by omega⟩ ft
  have prime : p.Prime := least ▸ Nat.minFac_prime hk.ne'
  have hp : p = 7 := by
    have bound : p ≤ 10 := by omega
    interval_cases p <;> first | rfl | revert prime; decide
  rw [hp] at least hi ⊢
  by_cases top : Fintype.card G = 27
  · exact FortyNine.endpoint top k ko least
  exact Strict.seven hk ko least n (by omega) ft

end ConductorDescent.Interval
