module

public import ConductorDescent.Interval.OddSlots

/-!
# Extremal differences when the two odd labels are opposite

A third nonzero label in that row would be even. Its difference
with the odd label of opposite sign is odd and has only a single
incidence, including both rows in the count.
-/

public section

namespace ConductorDescent.Interval

open Boundary

open Finset
open scoped Classical

variable {a b : Fin 3 → ℤ} {i j k : Fin 3}

private theorem odd_extreme (empty : (oddSites b).card = 0)
    (ne : i ≠ j) (pair : oddSites a = {i, j}) (opp : a j = -a i)
    (other : k ≠ i) (last : k ≠ j)
    (sign : (a k < 0 ∧ 0 < a i) ∨ (0 < a k ∧ a i < 0)) :
    Isolated a b (some i) (some k) := by
  have odd := (odd_pair pair).1
  have even : Even (a k) := by
    apply Int.not_odd_iff_even.mp
    intro h
    have mem : k ∈ oddSites a := mem_filter.mpr ⟨mem_univ _, h⟩
    simp [pair, other, last] at mem
  have gap_odd : Odd (a i - a k) := Int.odd_sub.mpr (iff_of_true odd even)
  refine ⟨?_, ?_, fun l m => even_gap empty l m gap_odd⟩
  · change a i - a k ≠ 0
    omega
  intro l m eq
  have cases (x : Option (Fin 3)) : x = none ∨ x = some i ∨ x = some j ∨ x = some k := by
    cases x <;> simp
    omega
  rw [Int.odd_iff] at odd
  obtain ⟨c, hc⟩ := even
  rcases cases l with rfl | rfl | rfl | rfl <;>
    rcases cases m with rfl | rfl | rfl | rfl <;>
    simp only [gap, Option.elim_none, Option.elim_some] at eq <;> first | exact ⟨rfl, rfl⟩ | omega

/-- The remaining slot must be at height zero. -/
theorem opposite_remaining (empty : (oddSites b).card = 0)
    (ne : i ≠ j) (pair : oddSites a = {i, j}) (opp : a j = -a i)
    (no : ∀ x y, ¬ Isolated a b x y) (k : Fin 3) (other : k ≠ i) (last : k ≠ j) :
    a k = 0 := by
  have odd := (odd_pair pair).1
  rw [Int.odd_iff] at odd
  by_contra nz
  by_cases sign : (a k < 0 ∧ 0 < a i) ∨ (0 < a k ∧ a i < 0)
  · exact no _ _ (odd_extreme empty ne pair opp other last sign)
  have rev : oddSites a = {j, i} := pair.trans (pair_comm _ _)
  exact no _ _ (odd_extreme empty ne.symm rev (by omega) last other (by omega))

end ConductorDescent.Interval
