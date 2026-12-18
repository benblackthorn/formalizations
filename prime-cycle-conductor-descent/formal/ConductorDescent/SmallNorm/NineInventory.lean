module

public import ConductorDescent.SmallNorm.NineSeventhCodes
public import ConductorDescent.SmallNorm.NineFifteenthCodes
public import ConductorDescent.SmallNorm.ShortBlocks

/-!
# The marked inventories at order 9

Select a block through the first uncovered mark. The remaining
size determines the free blocks. Each equality below matches the
entire multiset, including any coincident free cycles.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Nine

variable {X : Multiset ℕ}

private theorem heptad_choices : ∀ a b c, SelectThree 9 a b c →
    (a = 1 ∧ b = 1 ∧ c = 1 ∧ (threePart a b c).card = 9) ∨
    (a = 2 ∧ b = 3 ∧ c = 0 ∧ (threePart a b c).card = 12) ∨
    (a = 3 ∧ b = 0 ∧ c = 0 ∧ (threePart a b c).card = 7) := by
  unfold SelectThree Remainder
  decide +kernel

theorem heptad_inventory (len : X.card = 9) (split : Blocks (X + bag heptad)) :
    (∃ x, X = bag (Seventh.fourFive x)) ∨
    (∃ x, X = bag (Seventh.pairsThree x)) := by
  obtain ⟨a, b, c, sel, Y, tail, eq⟩ := select_three split
  have size := congrArg Multiset.card eq
  rw [Multiset.card_add, Multiset.card_add, bag_card, len] at size
  rw [len] at sel
  rcases heptad_choices a b c sel with
    ⟨rfl, rfl, rfl, count⟩ |
    ⟨rfl, rfl, rfl, count⟩ |
    ⟨rfl, rfl, rfl, count⟩
  · obtain ⟨x, rfl⟩ := tail.three (by omega)
    right
    refine ⟨x, ?_⟩
    have test : ∀ (x : Fin (35 + 1)),
        threePart 1 1 1 + block 3 x =
          bag (Seventh.pairsThree x) + bag heptad := by
      decide +kernel
    exact add_right_cancel (eq.trans (test x))
  · obtain rfl : Y = 0 := Multiset.card_eq_zero.mp (by omega)
    left
    refine ⟨0, ?_⟩
    have test :
        threePart 2 3 0 + 0 =
          bag (Seventh.fourFive 0) + bag heptad := by
      decide +kernel
    exact add_right_cancel (eq.trans test)
  · obtain ⟨x, rfl⟩ := tail.five (by omega)
    left
    refine ⟨x, ?_⟩
    have test : ∀ (x : Fin (21 + 1)),
        threePart 3 0 0 + block 5 x =
          bag (Seventh.fourFive x) + bag heptad := by
      decide +kernel
    exact add_right_cancel (eq.trans (test x))

private theorem rest_choices : ∀ a b c d, SelectFour 9 rest a b c d →
    (a = 1 ∧ b = 1 ∧ c = 3 ∧ d = 0 ∧ (fourPart rest a b c d).card = 13) ∨
    (a = 1 ∧ b = 3 ∧ c = 0 ∧ d = 0 ∧ (fourPart rest a b c d).card = 10) ∨
    (a = 3 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ (fourPart rest a b c d).card = 7) := by
  unfold SelectFour Remainder
  decide +kernel

theorem rest_inventory (len : X.card = 9) (split : Blocks (X + bag rest)) :
    (∃ x, ∃ y, X = bag (Seventh.threeSix x y)) := by
  obtain ⟨a, b, c, d, sel, Y, tail, eq⟩ := select_four (by decide) split
  have size := congrArg Multiset.card eq
  rw [Multiset.card_add, Multiset.card_add, bag_card, len] at size
  rw [len] at sel
  rcases rest_choices a b c d sel with
    ⟨rfl, rfl, rfl, rfl, count⟩ |
    ⟨rfl, rfl, rfl, rfl, count⟩ |
    ⟨rfl, rfl, rfl, rfl, count⟩
  · obtain rfl : Y = 0 := Multiset.card_eq_zero.mp (by omega)
    refine ⟨25, 30, ?_⟩
    have test :
        fourPart rest 1 1 3 0 + 0 =
          bag (Seventh.threeSix 25 30) + bag rest := by
      decide +kernel
    exact add_right_cancel (eq.trans test)
  · obtain ⟨x, rfl⟩ := tail.three (by omega)
    refine ⟨30, x, ?_⟩
    have test : ∀ (x : Fin (35 + 1)),
        fourPart rest 1 3 0 0 + block 3 x =
          bag (Seventh.threeSix 30 x) + bag rest := by
      decide +kernel
    exact add_right_cancel (eq.trans (test x))
  · obtain ⟨x, y, rfl⟩ := tail.six (by omega)
    refine ⟨x, y, ?_⟩
    have test : ∀ (x : Fin (35 + 1)) (y : Fin (35 + 1)),
        fourPart rest 3 0 0 0 + (block 3 x + block 3 y) =
          bag (Seventh.threeSix x y) + bag rest := by
      intro x
      fin_cases x <;> decide +kernel
    exact add_right_cancel (eq.trans (test x y))

private theorem fifteen_choices : ∀ a b c d, SelectFour 9 fifteen a b c d →
    (a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 3 ∧ (fourPart fifteen a b c d).card = 13) ∨
    (a = 1 ∧ b = 0 ∧ c = 2 ∧ d = 0 ∧ (fourPart fifteen a b c d).card = 8) ∨
    (a = 1 ∧ b = 0 ∧ c = 3 ∧ d = 1 ∧ (fourPart fifteen a b c d).card = 13) ∨
    (a = 2 ∧ b = 1 ∧ c = 0 ∧ d = 0 ∧ (fourPart fifteen a b c d).card = 8) ∨
    (a = 2 ∧ b = 2 ∧ c = 0 ∧ d = 0 ∧ (fourPart fifteen a b c d).card = 10) := by
  unfold SelectFour Remainder
  decide +kernel

theorem fifteen_inventory (len : X.card = 9) (split : Blocks (X + bag fifteen)) :
    X = bag Fifteenth.rightSeven ∨
    X = bag Fifteenth.leftSeven ∨
    (∃ x, X = bag (Fifteenth.freeFive x)) ∨
    (∃ x, X = bag (Fifteenth.freeThree x)) := by
  obtain ⟨a, b, c, d, sel, Y, tail, eq⟩ := select_four (by decide) split
  have size := congrArg Multiset.card eq
  rw [Multiset.card_add, Multiset.card_add, bag_card, len] at size
  rw [len] at sel
  rcases fifteen_choices a b c d sel with
    ⟨rfl, rfl, rfl, rfl, count⟩ |
    ⟨rfl, rfl, rfl, rfl, count⟩ |
    ⟨rfl, rfl, rfl, rfl, count⟩ |
    ⟨rfl, rfl, rfl, rfl, count⟩ |
    ⟨rfl, rfl, rfl, rfl, count⟩
  · obtain rfl : Y = 0 := Multiset.card_eq_zero.mp (by omega)
    left
    have test :
        fourPart fifteen 1 0 1 3 + 0 =
          bag (Fifteenth.rightSeven) + bag fifteen := by
      decide +kernel
    exact add_right_cancel (eq.trans test)
  · obtain ⟨x, rfl⟩ := tail.five (by omega)
    right
    right
    left
    refine ⟨x, ?_⟩
    have test : ∀ (x : Fin (21 + 1)),
        fourPart fifteen 1 0 2 0 + block 5 x =
          bag (Fifteenth.freeFive x) + bag fifteen := by
      decide +kernel
    exact add_right_cancel (eq.trans (test x))
  · obtain rfl : Y = 0 := Multiset.card_eq_zero.mp (by omega)
    right
    left
    have test :
        fourPart fifteen 1 0 3 1 + 0 =
          bag (Fifteenth.leftSeven) + bag fifteen := by
      decide +kernel
    exact add_right_cancel (eq.trans test)
  · obtain ⟨x, rfl⟩ := tail.five (by omega)
    right
    right
    left
    refine ⟨x, ?_⟩
    have test : ∀ (x : Fin (21 + 1)),
        fourPart fifteen 2 1 0 0 + block 5 x =
          bag (Fifteenth.freeFive x) + bag fifteen := by
      decide +kernel
    exact add_right_cancel (eq.trans (test x))
  · obtain ⟨x, rfl⟩ := tail.three (by omega)
    right
    right
    right
    refine ⟨x, ?_⟩
    have test : ∀ (x : Fin (35 + 1)),
        fourPart fifteen 2 2 0 0 + block 3 x =
          bag (Fifteenth.freeThree x) + bag fifteen := by
      decide +kernel
    exact add_right_cancel (eq.trans (test x))

end ConductorDescent.SmallNorm.Time.Nine
