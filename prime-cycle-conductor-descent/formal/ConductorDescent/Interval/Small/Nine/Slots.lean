module

public import ConductorDescent.Interval.Small.Nine.Alphabet
public import ConductorDescent.Interval.Small.Nine.Words

/-!
# Numbering the four shapes with signs
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}
variable {ξ a b c x y : ℂ} {i j s l : ℕ}

private theorem bag_eq (ξ a b : ℂ) (w : ℕ → ℕ) : bag ξ a b w =
    {read ξ a b (w 0)} + {read ξ a b (w 1)} + {read ξ a b (w 2)} +
      {read ξ a b (w 3)} + {read ξ a b (w 4)} + {read ξ a b (w 5)} +
      {read ξ a b (w 6)} + {read ξ a b (w 7)} + {read ξ a b (w 8)} := by
  rw [bag, Eight.row_array]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    Fin.val_zero, Fin.val_succ, add_assoc]
  rfl

theorem negative_three (h : IsPrimitiveRoot ξ 105) (hi : i % 105 < 15) :
    1 ::ₘ bag ξ a b (cut 3 i) = cycleBag 3 1 + cycleBag 7 (read ξ a b i) := by
  rw [Eight.array_three h, Eight.array_seven h, bag_eq]
  change 1 ::ₘ ({read ξ a b (35)} + {read ξ a b (70)} +
      {read ξ a b (i)} + {read ξ a b (i + 15)} +
      {read ξ a b (i + 30)} + {read ξ a b (i + 45)} +
      {read ξ a b (i + 60)} + {read ξ a b (i + 75)} +
      {read ξ a b (i + 90)}) = _
  simp only [read_base ξ a b (by decide : 35 < 105),
    read_base ξ a b (by decide : 70 < 105),
    read_add ξ a b hi (by decide : 15 + 15 ≤ 105),
    read_add ξ a b hi (by decide : 15 + 30 ≤ 105),
    read_add ξ a b hi (by decide : 15 + 45 ≤ 105),
    read_add ξ a b hi (by decide : 15 + 60 ≤ 105),
    read_add ξ a b hi (by decide : 15 + 75 ≤ 105),
    read_add ξ a b hi (by decide : 15 + 90 ≤ 105),
    one_mul, ← Multiset.singleton_add]
  ac_rfl

theorem negative_five (h : IsPrimitiveRoot ξ 105) (hi : i % 105 < 21) :
    1 ::ₘ bag ξ a b (cut 5 i) = cycleBag 5 1 + cycleBag 5 (read ξ a b i) := by
  rw [Eight.array_five h, Eight.array_five h, bag_eq]
  change 1 ::ₘ ({read ξ a b (21)} + {read ξ a b (42)} +
      {read ξ a b (63)} + {read ξ a b (84)} +
      {read ξ a b (i)} + {read ξ a b (i + 21)} +
      {read ξ a b (i + 42)} + {read ξ a b (i + 63)} +
      {read ξ a b (i + 84)}) = _
  simp only [read_base ξ a b (by decide : 21 < 105),
    read_base ξ a b (by decide : 42 < 105),
    read_base ξ a b (by decide : 63 < 105),
    read_base ξ a b (by decide : 84 < 105),
    read_add ξ a b hi (by decide : 21 + 21 ≤ 105),
    read_add ξ a b hi (by decide : 21 + 42 ≤ 105),
    read_add ξ a b hi (by decide : 21 + 63 ≤ 105),
    read_add ξ a b hi (by decide : 21 + 84 ≤ 105),
    one_mul, ← Multiset.singleton_add]
  ac_rfl

theorem negative_seven (h : IsPrimitiveRoot ξ 105) (hi : i % 105 < 35) :
    1 ::ₘ bag ξ a b (cut 7 i) = cycleBag 7 1 + cycleBag 3 (read ξ a b i) := by
  rw [Eight.array_seven h, Eight.array_three h, bag_eq]
  change 1 ::ₘ ({read ξ a b (15)} + {read ξ a b (30)} +
      {read ξ a b (45)} + {read ξ a b (60)} +
      {read ξ a b (75)} + {read ξ a b (90)} +
      {read ξ a b (i)} + {read ξ a b (i + 35)} +
      {read ξ a b (i + 70)}) = _
  simp only [read_base ξ a b (by decide : 15 < 105),
    read_base ξ a b (by decide : 30 < 105),
    read_base ξ a b (by decide : 45 < 105),
    read_base ξ a b (by decide : 60 < 105),
    read_base ξ a b (by decide : 75 < 105),
    read_base ξ a b (by decide : 90 < 105),
    read_add ξ a b hi (by decide : 35 + 35 ≤ 105),
    read_add ξ a b hi (by decide : 35 + 70 ≤ 105),
    one_mul, ← Multiset.singleton_add]
  ac_rfl

theorem positive_bag (h : IsPrimitiveRoot ξ 105) (hi : i % 105 < 35) (hj : j % 105 < 21) :
    bag ξ a b (full i j) = {1} + (cycleBag 3 (read ξ a b i) + cycleBag 5 (read ξ a b j)) := by
  rw [Eight.array_three h, Eight.array_five h, bag_eq]
  change {read ξ a b (0)} + {read ξ a b (i)} +
      {read ξ a b (i + 35)} + {read ξ a b (i + 70)} +
      {read ξ a b (j)} + {read ξ a b (j + 21)} +
      {read ξ a b (j + 42)} + {read ξ a b (j + 63)} +
      {read ξ a b (j + 84)} = _
  simp only [read_base ξ a b (by decide : 0 < 105), pow_zero,
    read_add ξ a b hi (by decide : 35 + 35 ≤ 105), read_add ξ a b hi (by decide : 35 + 70 ≤ 105),
    read_add ξ a b hj (by decide : 21 + 21 ≤ 105), read_add ξ a b hj (by decide : 21 + 42 ≤ 105),
    read_add ξ a b hj (by decide : 21 + 63 ≤ 105), read_add ξ a b hj (by decide : 21 + 84 ≤ 105)]
  ac_rfl

end ConductorDescent.Interval.Small.NineSites
