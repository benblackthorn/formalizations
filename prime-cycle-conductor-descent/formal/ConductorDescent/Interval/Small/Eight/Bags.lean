module

public import ConductorDescent.Interval.Small.Eight.Words
public import ConductorDescent.Interval.Small.Eight.Positive
import ConductorDescent.SmallNorm.Generators

/-!
# Reading the three kinds of exponent list
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}

variable {ξ : ℂ} {i j : ℕ}


/-- Multiset of eight letters decoded from the exponent list f. -/
@[expose]
noncomputable def bag (ξ a b : ℂ) (f : ℕ → ℕ) : Multiset ℂ :=
  rowBag (fun i : Fin 8 => NineSites.read ξ a b (f i.val))

/-- List n gives X for some bases 1, a and b with pairwise distinct 105th powers. -/
@[expose]
def Fits (ξ : ℂ) (X : Multiset ℂ) (n : ℕ) : Prop :=
  ∃ a b, NineSites.Apart a b ∧ X = bag ξ a b (word n)

theorem negative_bag (h : IsPrimitiveRoot ξ 105) (e : ξ ^ 35 = root 3)
    (hi : i % 105 < 35) (hj : j % 105 < 35) :
    bag ξ a b (negative i j) = root 3 ::ₘ root 3 ^ 2 ::ₘ
      (cycleBag 3 (NineSites.read ξ a b i) + cycleBag 3 (NineSites.read ξ a b j)) := by
  have f : ξ ^ 70 = root 3 ^ 2 := by rw [← e, ← pow_mul]
  rw [bag, Eight.row_array, Fin.sum_univ_eight, Eight.array_three h, Eight.array_three h]
  simp only [negative, Fin.val_zero, Fin.val_one,
    show (2 : Fin 8).val = 2 from rfl,
    show (3 : Fin 8).val = 3 from rfl,
    show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl,
    show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl,
    Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, ↓reduceIte, Nat.add_zero,
    NineSites.read_base ξ a b (by decide : 35 < 105),
    NineSites.read_base ξ a b (by decide : 70 < 105),
    NineSites.read_add ξ a b hi (by decide : 35 + 35 ≤ 105),
    NineSites.read_add ξ a b hi (by decide : 35 + 70 ≤ 105),
    NineSites.read_add ξ a b hj (by decide : 35 + 35 ≤ 105),
    NineSites.read_add ξ a b hj (by decide : 35 + 70 ≤ 105),
    Multiset.singleton_add, Multiset.cons_add, f, e]

theorem seven_bag (h : IsPrimitiveRoot ξ 105) (hi : i % 105 < 15) :
    bag ξ a b (seven i) = 1 ::ₘ cycleBag 7 (NineSites.read ξ a b i) := by
  rw [bag, Eight.row_array, Fin.sum_univ_eight, Eight.array_seven h]
  simp only [seven, Fin.val_zero, Fin.val_one,
    show (2 : Fin 8).val = 2 from rfl,
    show (3 : Fin 8).val = 3 from rfl,
    show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl,
    show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl, Nat.reduceLT,
    Nat.reduceSub, Nat.reduceMul, ↓reduceIte, Nat.add_zero,
    NineSites.read_base ξ a b (by decide : 0 < 105), pow_zero,
    NineSites.read_add ξ a b hi (by decide : 15 + 15 ≤ 105),
    NineSites.read_add ξ a b hi (by decide : 15 + 30 ≤ 105),
    NineSites.read_add ξ a b hi (by decide : 15 + 45 ≤ 105),
    NineSites.read_add ξ a b hi (by decide : 15 + 60 ≤ 105),
    NineSites.read_add ξ a b hi (by decide : 15 + 75 ≤ 105),
    NineSites.read_add ξ a b hi (by decide : 15 + 90 ≤ 105),
    Multiset.singleton_add, Multiset.cons_add]

theorem five_bag (h : IsPrimitiveRoot ξ 105) (e : ξ ^ 35 = root 3) :
    root 3 ::ₘ root 3 ^ 2 ::ₘ bag ξ a b five =
      cycleBag 5 (root 3) + cycleBag 5 (root 3 ^ 2) := by
  have f : ξ ^ 70 = root 3 ^ 2 := by rw [← e, ← pow_mul]
  have add (i j : ℕ) : ξ ^ i * ξ ^ j = ξ ^ ((i + j) % 105) := by rw [mod_power h, pow_add]
  rw [← f, ← e, Eight.array_five h, Eight.array_five h, bag, Eight.row_array, Fin.sum_univ_eight]
  have lookup (i : Fin 8) :
      NineSites.read ξ a b (five i.val) = ξ ^ five i.val :=
    NineSites.read_base _ _ _ (Nat.mod_lt _ (by decide))
  simp only [lookup, add, Nat.reduceAdd, Nat.reduceMod, Multiset.singleton_add, Multiset.cons_add]
  rw [Multiset.cons_swap (ξ ^ 14) (ξ ^ 70), Multiset.cons_swap (ξ ^ 98) (ξ ^ 70),
    Multiset.cons_swap (ξ ^ 77) (ξ ^ 70), Multiset.cons_swap (ξ ^ 56) (ξ ^ 70)]
  rfl

end ConductorDescent.Interval.Small.EightSites
