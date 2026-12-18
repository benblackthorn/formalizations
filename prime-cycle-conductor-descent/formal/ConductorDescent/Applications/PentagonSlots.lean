module

public import ConductorDescent.Applications.PentagonRounds

/-!
# The initial four free slots

Read the physical counts at the first member of each pentagon.
The correction at zero has already been removed there, leaving
exactly four free slots.
-/

public section

namespace ConductorDescent.Pentagon.Grid

variable {q : ℕ} [NeZero q]

theorem stock_mass {F : Frame q 2} (h : Sized F) : ∑ d, stock F d = 24 := by
  rw [show stock F = fun d => ∑ j, F j d from rfl, Finset.sum_comm]
  simp only [h _, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]

omit [NeZero q] in
theorem single_parent (F : Frame q 2) (d : Digit q) :
    parent (m := 1) F 0 d = stock F d := by
  rw [stock, cyclic_sum, Finset.sum_range_succ, Finset.sum_range_one]
  simp [parent]

theorem first_digit (q a j : ℕ) :
    5 * (↑(a*q+j) : Digit q) = 5 * (↑j : Digit q) := by
  have he : (5 : Digit q) * (q : Digit q) = 0 := by
    rw [← Nat.cast_ofNat (R := Digit q) (n := 5), ← Nat.cast_mul, ZMod.natCast_self]
  rw [Nat.cast_add, Nat.cast_mul, mul_add, mul_left_comm, he, mul_zero, zero_add]

theorem four_slots {s : Stock q} (h : Entire s) (hs : ∑ d, s d = 24) :
    ∑ d ∈ Finset.range q, s d = 4 := by
  have he : ∑ d, (s d + mark d) = 25 := by
    rw [Finset.sum_add_distrib, hs]
    simp [mark]
  rw [cyclic_sum, segments] at he
  have hz : ∑ d ∈ Finset.range q, mark (↑d : Digit q) = 1 := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (NeZero.pos q))]
    · simp [mark]
    intro d hd hn
    have hn' : (d : Digit q) ≠ 0 := by
      have hl := Finset.mem_range.mp hd
      exact fun hh => hn (by
        rw [← ZMod.val_natCast_of_lt (n := 5*q) (a := d) (by omega), hh, ZMod.val_zero])
    exact ite_eq_right hn'
  have ht (a : ℕ) :
      ∑ d ∈ Finset.range q, (s ↑(a*q+d) + mark (↑(a*q+d) : Digit q)) =
        (∑ d ∈ Finset.range q, s d) + 1 := by
    rw [← hz, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => h _ _ (first_digit q a d)
  simp only [ht, Finset.sum_const, Finset.card_range, smul_eq_mul] at he
  omega

end ConductorDescent.Pentagon.Grid
