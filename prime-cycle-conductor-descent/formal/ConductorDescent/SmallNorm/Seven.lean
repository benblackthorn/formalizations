module

public import ConductorDescent.SmallNorm.Nonzero
import ConductorDescent.SmallNorm.EarlySeven
import ConductorDescent.SmallNorm.MixedBlocks
import ConductorDescent.SmallNorm.Order25
import ConductorDescent.SmallNorm.Order26
import ConductorDescent.SmallNorm.Order27

/-!
# Nonvanishing through the endpoint from least prime seven

For least prime seven the row partitions, projected values and
directed counts exhaust the orders through twenty-seven. For larger
least primes the norm-two argument has no restriction on the length.
-/

public section

namespace ConductorDescent.SmallNorm

universe u

variable {k p : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

/-- No zero row sum for least prime seven through order twenty-seven. -/
theorem seven (ho : Odd k) (least : 7 = k.minFac) (size : Fintype.card G ≤ 27)
    (pair : (A, B) ∈ legendrePairs k G) : rowSum A ≠ 0 := by
  rcases (show Fintype.card G ≤ 23 ∨ Fintype.card G = 24 ∨ Fintype.card G = 25 ∨
      Fintype.card G = 26 ∨ Fintype.card G = 27 by omega) with n | n | n | n | n
  · exact seven_through_23 ho least n pair
  · exact seven_at_24 ho least n pair
  · exact seven_at_25 ho least n pair
  · exact seven_at_26 ho least n pair
  exact seven_at_27 ho least n pair

/-- For every least prime from seven on, a row sum is nonzero
through the final order of the interval. -/
theorem nonzero_from_seven (hk : 1 < k) (least : p = k.minFac) (lo : 7 ≤ p)
    (size : Fintype.card G ≤ 4 * p - 1) (pair : (A, B) ∈ legendrePairs k G) :
    rowSum A ≠ 0 := by
  have pp : p.Prime := by rw [least]; exact Nat.minFac_prime hk.ne'
  rcases seven_gap pp lo with rfl | large
  · have ho : Odd k := Nat.not_even_iff_odd.mp fun h => by
      have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) (even_iff_two_dvd.mp h)
      omega
    exact seven ho least size pair
  exact nonzero hk least large pair

end ConductorDescent.SmallNorm
