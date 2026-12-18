module

public import ConductorDescent.Interval.Small.Nine.Catalogue

/-!
# Placing a triangle and a pentagon
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}
variable {ξ a b c x y : ℂ} {i j s l : ℕ}


theorem realizes_positive (h : IsPrimitiveRoot ξ 105) (na : a ≠ 0) (nb : b ≠ 0)
    (eq : X = {1} + (cycleBag 3 a + cycleBag 5 b)) : Fits ξ X := by
  by_cases ha : a ^ 105 = 1
  · obtain ⟨i, hi, rot⟩ := inside (p := 3) (m := 35) h (by decide) (by decide) na ha
    obtain ⟨j, hj, x, y, sep, rot'⟩ :=
      base_shift (p := 5) (m := 21) h (by decide) (by decide) nb
    let u := 74 + i * 22 + j
    refine ⟨u, by unfold u; omega, x, y, sep, ?_⟩
    have w : word u = full i (offset 21 j) := by
      have ge : 74 ≤ u := by unfold u; omega
      have lt : u < 844 := by unfold u; omega
      have d : (u - 74) / 22 = i := by unfold u; omega
      have r : (u - 74) % 22 = j := by unfold u; omega
      unfold word
      split_ifs <;> first | omega | rw [d, r]
    rw [w, positive_bag h (by omega) (by unfold offset; split <;> omega),
      read_base _ _ _ (by omega), eq, rot, rot']
  by_cases hb : b ^ 105 = 1
  · obtain ⟨j, hj, rot⟩ := inside (p := 5) (m := 21) h (by decide) (by decide) nb hb
    refine ⟨844 + j, by omega, a, 0, spare na ha, ?_⟩
    have w : word (844 + j) = full 105 j := by
      unfold word
      split_ifs <;> first | omega | rw [Nat.add_sub_cancel_left]
    rw [w, positive_bag h (by decide) (by omega), read_first, read_base _ _ _ (by omega), eq, rot]
  by_cases same : a ^ 105 = b ^ 105
  · obtain ⟨j, hj, rot⟩ := rotation (p := 5) (m := 21) h (by decide) (by decide) na nb same
    refine ⟨865 + j, by omega, a, 0, spare na ha, ?_⟩
    have w : word (865 + j) = full 105 (105 + j) := by
      unfold word
      split_ifs <;> first | omega | rw [Nat.add_sub_cancel_left]
    rw [w, positive_bag h (by decide) (by omega), read_add (m := 21) _ _ _ (by decide)
      (by omega), read_first, eq, rot]
  refine ⟨886, by decide, a, b, ⟨ha, hb, same⟩, ?_⟩
  rw [show word 886 = full 105 210 by rfl, positive_bag h (by decide) (by decide),
    read_first, read_second, eq]

end ConductorDescent.Interval.Small.NineSites
