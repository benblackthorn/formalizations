module

public import ConductorDescent.Applications.ArcKey

/-!
# Representatives and their multiplicities

Choose a minimum of the smaller signed key over ten rotations.
At each minimum count the run of strictly larger rotations
immediately following it. The two translations and, where
distinct, the two mirrors give the remaining multiplicity.
-/

public section

namespace ConductorDescent.Pentagon.Parity

/-- Strictly larger keys through the next n positions. -/
@[expose]
def strict (F : Row) (n : ℕ) :=
  (List.range n).all fun j => decide (lower F < lower (spin (j+1) F))

/-- Number of forward rotations covered by a representative. -/
@[expose]
def span (F : Row) :=
  1 + (strict F 1).toNat + 3*(strict F 4).toNat + 5*(strict F 9).toNat

/-- Count the reflected copies when both are strictly larger. -/
@[expose]
def wide (F : Row) :=
  decide (number F < number (mirror F)) &&
    decide (number F < number (roll 1 (mirror F)))

/-- All conditions on one representative. -/
structure Leader (F : Row) : Prop where
  good : Good F
  least : ∀ i < 10, lower F ≤ lower (spin i F)
  forward : number F < number (roll 1 F)
  inverse : number F ≤ number (mirror F)
  other : number F ≤ number (roll 1 (mirror F))

/-- Admissibility of a packed representative. -/
@[expose]
def Admits (x : ℕ) : Prop := x < 2^150 ∧ Leader (read x)

/-- Number of raw arrays represented. -/
@[expose]
def mass (x : ℕ) := 2 * (1+(wide (read x)).toNat) * span (read x)

variable {F : Row} {i n : ℕ}

theorem span_le (F : Row) : span F ≤ 10 := by
  rw [span]
  cases strict F 1 <;> cases strict F 4 <;> cases strict F 9 <;> decide

private theorem smaller (h : strict F n = true) (hi : i < n) :
    lower F < lower (spin (i+1) F) := by
  simp only [strict, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h i hi

theorem before (hi : 0 < i) (he : i < span F) : lower F < lower (spin i F) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [span] at he
  by_cases h₉ : strict F 9 = true
  · exact smaller h₉ (by have := span_le F; rw [span] at this; omega)
  rw [Bool.eq_false_iff.mpr h₉, Bool.toNat_false] at he
  by_cases h₄ : strict F 4 = true
  · rw [h₄, Bool.toNat_true] at he
    cases h : strict F 1 <;> rw [h] at he <;> exact smaller h₄ (by simp at he; omega)
  rw [Bool.eq_false_iff.mpr h₄, Bool.toNat_false] at he
  cases h : strict F 1 <;> rw [h] at he <;> simp at he
  exact smaller h (by omega)

end ConductorDescent.Pentagon.Parity
