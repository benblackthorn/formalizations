module

public import ConductorDescent.SmallNorm.Nonzero
import ConductorDescent.SmallNorm.Nine
import ConductorDescent.SmallNorm.ThreeAtTen
import ConductorDescent.SmallNorm.Eleven

/-!
# Nonvanishing through order eleven when the least prime is three

The last three orders at least prime three use the individual
time-group arguments. Together with the results for larger least
primes this excludes a zero row sum through the endpoint.
-/

public section

namespace ConductorDescent.SmallNorm

universe u

variable {k p : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

/-- A nonzero row sum through order eleven for least prime three. -/
theorem three (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G ≤ 11)
    (pair : (A, B) ∈ legendrePairs k G) : rowSum A ≠ 0 := by
  rcases (show Fintype.card G ≤ 9 ∨ Fintype.card G = 10 ∨ Fintype.card G = 11 by omega) with
    early | ten | eleven
  · exact nonzero_through_nine ho least early pair
  · exact three_at_10 ho least ten pair
  exact three_at_11 ho least eleven pair

end ConductorDescent.SmallNorm
