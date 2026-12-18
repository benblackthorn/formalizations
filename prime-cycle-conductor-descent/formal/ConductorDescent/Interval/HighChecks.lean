module

public import ConductorDescent.Interval.HighTest

/-!
# All positive largest entries

The sorted triples at the two primes are checked by largest entry.
No change of generator is needed for this one-row test.
-/

public section

namespace ConductorDescent.Interval.High

open ConductorDescent.Interval.Dyadic

private theorem seven (k : ℕ) (lo : 0 < k) (hi : k < 7) : band 7 k = true := by
  rcases show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega with
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem five (k : ℕ) (lo : 0 < k) (hi : k < 5) : band 5 k = true := by
  rcases show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega with rfl | rfl | rfl | rfl
  all_goals decide +kernel

theorem checked {p i j k : ℕ} (allowed : p = 5 ∨ p = 7)
    (a : i ≤ j) (b : j ≤ k) (lo : 0 < k) (hi : k < p) : check p i j k = true := by
  have ok : band p k = true := by
    rcases allowed with rfl | rfl
    · exact five k lo hi
    exact seven k lo hi
  simp only [band,List.all_eq_true,List.mem_range] at ok
  exact ok j (by omega) i (by omega)

end ConductorDescent.Interval.High
