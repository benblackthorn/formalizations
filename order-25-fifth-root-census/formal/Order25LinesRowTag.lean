module

public import Order25LinesCentral
public import Order25FourMass
import Order25LinesPeriods

/-! Count the row permutations of each type. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical

open LegendrePairs.Order25.FourByFour (Row rows)
open Order25.RowIncidence.Geometry (Aff sizes)

/-- Group a row permutation by its affine cycle type or put it in the excluded class. -/
noncomputable def rowTag (r : Perm5) : Row :=
  if r = Equiv.refl _ then .id else if Opposite r then .twoTwo
  else if Quarter r then .four else if Winds r then .five else .excluded

theorem row_tests (r : Perm5) :
    (rowTag r = .id ↔ r = Equiv.refl _) ∧
    (rowTag r = .twoTwo ↔ Opposite r) ∧
    (rowTag r = .four ↔ Quarter r) ∧
    (rowTag r = .five ↔ Winds r) ∧
    (rowTag r = .excluded ↔ ¬Allowed r) := by
  by_cases h0 : r = Equiv.refl _
  · subst r
    have h2 : ¬Opposite (Equiv.refl F) := fun h => (mirror_tests h).1 rfl
    have h4 : ¬Quarter (Equiv.refl F) := fun h => (twice_tests h).1 (fun _ => rfl)
    have h5 : ¬Winds (Equiv.refl F) := fun h => advance_test h (fun _ => rfl)
    simp [rowTag,Allowed,h2,h4,h5]
  by_cases h2 : Opposite r
  · have h4 : ¬Quarter r := fun h => (twice_tests h).1 (mirror_tests h2).2
    have h5 : ¬Winds r := fun h => advance_test h (fourth_of_second (mirror_tests h2).2)
    simp [rowTag,Allowed,h0,h2,h4,h5]
  by_cases h4 : Quarter r
  · have h5 : ¬Winds r := fun h => advance_test h (twice_tests h4).2
    simp [rowTag,Allowed,h0,h2,h4,h5]
  by_cases h5 : Winds r <;> simp [rowTag,Allowed,h0,h2,h4,h5]

theorem tagged_zero (r : Perm5) (a : Aff) (h : rowTag r = .excluded) :
    FourByFour.fixed act (r,a) = 0 :=
  excluded_zero r a ((row_tests r).2.2.2.2.mp h)

/-- Count the row permutations assigned to a particular type in the fixed-point table. -/
@[expose]
noncomputable def rowMass (i : Row) : ℕ :=
  ∑ r : Perm5, if rowTag r = i then 1 else 0

theorem named_size (i : Row) (t : Perm5) (h : ∀ r, rowTag r = i ↔ Shadow r t) :
    rowMass i = Fintype.card (Roster t) := by
  unfold rowMass Roster
  calc
    _ = ∑ r : Perm5, if Shadow r t then 1 else 0 := by
      refine Finset.sum_congr rfl ?_
      intro r _
      by_cases he : Shadow r t
      · rw [ite_eq_left ((h r).mpr he),ite_eq_left he]
      · rw [ite_eq_right (fun h' => he ((h r).mp h')),ite_eq_right he]
    _ = _ := by rw [Fintype.card_subtype,← Finset.sum_filter]; simp

theorem row_mass (i : Row) : rowMass i = rows i := by
  have h1 : rowMass .id = 1 := by
    unfold rowMass
    simp [(fun r : Perm5 => (row_tests r).1)]
  have h2 : rowMass .twoTwo = 15 :=
    (named_size .twoTwo mirror (fun r => (row_tests r).2.1)).trans mirror_total
  have h4 : rowMass .four = 30 :=
    (named_size .four twice (fun r => (row_tests r).2.2.1)).trans twice_total
  have h5 : rowMass .five = 24 :=
    (named_size .five advance (fun r => (row_tests r).2.2.2.1)).trans advance_total
  cases i
  · exact h1
  · exact h2
  · exact h4
  · exact h5
  have total : rowMass .id + rowMass .twoTwo + rowMass .four + rowMass .five +
      rowMass .excluded = 120 := by
    unfold rowMass
    simp only [← Finset.sum_add_distrib]
    trans ∑ _r : Perm5, (1 : ℕ)
    · refine Finset.sum_congr rfl ?_
      intro r _
      cases rowTag r <;> simp
    · simpa using sizes.1
  rw [h1,h2,h4,h5] at total
  change rowMass .excluded = 50
  omega

end LegendrePairs.Order25.Lines.Orbit
