module

public import ConductorDescent.Interval.SevenCompletion

/-!
# A missing slice requires all five cube labels

Compare two multisets of fifteenth roots with the same sum.
If one has at most two entries and is not contained in the other,
the second completion is unbalanced. A pentagon occurs and supplies
five distinct cube labels.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary Finset

variable {X Y : Multiset ℂ}

private theorem unbalanced (cyc : Cycles 15 X) (bad : ¬ Balanced X) :
    5 ≤ (powerImage 3 X).card := by
  have pentagon : ∃ a ∈ roots 15, cycleBag 5 a ≤ X := by
    induction cyc with
    | nil => exact (bad (by simp [Balanced])).elim
    | @cons p a pp dv ha Y _ ih =>
      rw [show 15 = 3 * 5 by rfl] at dv
      rcases pp.dvd_mul.mp dv with l | r
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq pp (by decide)).mp l
        obtain ⟨c, hc, sub⟩ := ih (fun h => bad
          ((balanced_triangle (letter_ne_zero (by decide : 15 ≠ 0) ha)).add h))
        exact ⟨c, hc, sub.trans le_add_self⟩
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq pp (by decide)).mp r
        exact ⟨a, ha, le_self_add⟩
  obtain ⟨a, ha, sub⟩ := pentagon
  have image : powerImage 3 (cycleBag 5 a) ⊆ powerImage 3 X := by
    intro z hz
    exact Multiset.mem_toFinset.mpr
      (Multiset.mem_of_le (Multiset.map_le_map sub) (Multiset.mem_toFinset.mp hz))
  exact (distinct_powers (by decide : 15 ≠ 0) (by decide : Nat.Prime 3)
    (by decide : Nat.Prime 5) (by decide) _ ha).symm.trans_le (card_le_card image)

theorem exchange (left : AllLetters 15 X) (right : AllLetters 15 Y)
    (eq : X.sum = Y.sum) :
    ∃ Z, Z.card = 2 * X.card ∧ Balanced (X + Z) ∧
      (∀ z ∈ Z, z ^ 3 ∈ powerImage 3 X) ∧ Cycles 15 (Y + Z) := by
  obtain ⟨Z, hz, size, zero, bal, sub⟩ := complete_triangles left
  have cyc : Cycles 15 (Y + Z) := by
    refine fifteen_split ?_ (by rw [Multiset.sum_add, ← eq, ← Multiset.sum_add, zero])
    intro z hit
    exact (Multiset.mem_add.mp hit).elim (right z) (hz z)
  exact ⟨_, size, bal, sub, cyc⟩

theorem cube_labels_needed (left : AllLetters 15 X) (right : AllLetters 15 Y)
    (small : X.card < 3) (eq : X.sum = Y.sum) (miss : ¬ X ≤ Y) :
    5 ≤ (powerImage 3 X ∪ powerImage 3 Y).card := by
  obtain ⟨Z, _, bal, sub, cyc⟩ := exchange left right eq
  have enough := unbalanced cyc (fun h => miss (balanced_contained left small bal h))
  refine enough.trans (card_le_card ?_)
  intro z hit
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hit)
  rw [mem_union]
  rcases Multiset.mem_add.mp hw with l | r
  · exact .inr (Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ l))
  · exact .inl (sub _ r)

theorem cubes_le (X : Multiset ℂ) : (powerImage 3 X).card ≤ X.card :=
  (Multiset.toFinset_card_le _).trans_eq (Multiset.card_map _ _)

theorem four_outside {a : ℂ} (left : powerImage 3 X = {a})
    (all : 5 ≤ (powerImage 3 X ∪ powerImage 3 Y).card) :
    4 ≤ ((powerImage 3 Y).erase a).card := by
  rw [left, singleton_union] at all
  have h := card_erase_of_mem (mem_insert_self a (powerImage 3 Y))
  rw [erase_insert_eq_erase] at h
  omega

end ConductorDescent.Interval.Triangles
