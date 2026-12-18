module

public import ConductorDescent.Applications.DigitPivot
public import ConductorDescent.Applications.DigitTally

/-!
# The last column of an augmented system

If one lane has a solution with final coordinate one,
then no pivot can appear at the last column of that lane.
-/

public section

namespace ConductorDescent.DigitCheck

theorem Satisfies.no_final {w p s m : ℕ} {D : ℕ → Lanes} {z : Word}
    (h : Satisfies w p (s + 1) m D z) (hp : p < w) (hz : z s = 1) :
    (hit w (pivot w (s + 1) m D) s).testBit p = false := by
  rw [Bool.eq_false_iff, ne_eq, hit_bit, not_ne_iff]
  have he : score w p (s + 1) (pivot w (s + 1) m D s) z = 0 :=
    (h.clear hp s).normal hp s
  rw [score, Finset.sum_range_succ, Finset.sum_eq_zero (fun j hj =>
    mul_eq_zero_of_left (pivot_lower hp (Nat.lt_succ_self _) (Finset.mem_range.mp hj)) _),
    zero_add, hz, mul_one] at he
  exact he

end ConductorDescent.DigitCheck
