module

public import ConductorDescent.Interval.Small.Nine.Slots

/-!
# The 887 ordered lists of occurrences
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}
variable {ξ a b c x y : ℂ} {i j s l : ℕ}


/-- One of the 887 lists gives X for bases with distinct 105th powers. -/
@[expose]
def Fits (ξ : ℂ) (X : Multiset ℂ) : Prop :=
  ∃ n < 887, ∃ a b, Apart a b ∧ X = bag ξ a b (word n)

theorem base_shift (h : IsPrimitiveRoot ξ 105) (pp : p.Prime) (step : p * m = 105)
    (na : a ≠ 0) : ∃ i ≤ m, ∃ x y, Apart x y ∧
      cycleBag p a = cycleBag p (read ξ x y (offset m i)) := by
  by_cases ha : a ^ 105 = 1
  · obtain ⟨i, hi, eq⟩ := inside h pp step na ha
    have bound := Nat.le_of_dvd (by decide : 0 < 105) (show m ∣ 105 from
      ⟨p, by rw [Nat.mul_comm, step]⟩)
    exact ⟨i, hi.le, -1, 0, unused, by rwa [offset, ite_eq_left hi, read_base _ _ _ (by omega)]⟩
  exact ⟨m, le_rfl, a, 0, spare na ha, by simp [offset, read_first]⟩

theorem realizes_negative (h : IsPrimitiveRoot ξ 105) (np : p.Prime)
    (pair : (p = 3 ∧ q = 7) ∨ (p = 5 ∧ q = 5) ∨ (p = 7 ∧ q = 3))
    (na : a ≠ 0) (eq : 1 ::ₘ X = cycleBag q 1 + cycleBag p a) : Fits ξ X := by
  rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨i, hi, x, y, sep, rot⟩ := base_shift (m := 35) h np (by decide) na
    refine ⟨38 + i, by omega, x, y, sep, (Multiset.cons_inj_right 1).mp ?_⟩
    have w : word (38 + i) = cut 7 (offset 35 i) := by
      unfold word
      split_ifs <;> first | omega | rw [Nat.add_sub_cancel_left]
    rw [eq, rot, w, negative_seven h (by unfold offset; split <;> omega)]
  · obtain ⟨i, hi, x, y, sep, rot⟩ := base_shift (m := 21) h np (by decide) na
    refine ⟨16 + i, by omega, x, y, sep, (Multiset.cons_inj_right 1).mp ?_⟩
    have w : word (16 + i) = cut 5 (offset 21 i) := by
      unfold word
      split_ifs <;> first | omega | rw [Nat.add_sub_cancel_left]
    rw [eq, rot, w, negative_five h (by unfold offset; split <;> omega)]
  · obtain ⟨i, hi, x, y, sep, rot⟩ := base_shift (m := 15) h np (by decide) na
    refine ⟨i, by omega, x, y, sep, (Multiset.cons_inj_right 1).mp ?_⟩
    rw [eq, rot, word, ite_eq_left (show i < 16 by omega),
      negative_three h (by unfold offset; split <;> omega)]

end ConductorDescent.Interval.Small.NineSites
