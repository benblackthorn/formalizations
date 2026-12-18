module

public import ConductorDescent.SmallNorm.ElevenSeventhCodes
public import ConductorDescent.SmallNorm.ElevenFifteenthCodes
public import ConductorDescent.SmallNorm.ShortBlocks

/-!
# The marked inventories at order 11

Select a block through the first uncovered mark. The remaining
size determines the free blocks. Each equality below matches the
entire multiset, including any coincident free cycles.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven

variable {X : Multiset ℕ}

private theorem heptad_choices : ∀ a b c, SelectThree 11 a b c →
    (a = 1 ∧ b = 1 ∧ c = 1 ∧ (threePart a b c).card = 9) ∨
    (a = 1 ∧ b = 1 ∧ c = 2 ∧ (threePart a b c).card = 11) ∨
    (a = 1 ∧ b = 2 ∧ c = 1 ∧ (threePart a b c).card = 11) ∨
    (a = 2 ∧ b = 1 ∧ c = 1 ∧ (threePart a b c).card = 11) ∨
    (a = 3 ∧ b = 0 ∧ c = 0 ∧ (threePart a b c).card = 7) := by
  unfold SelectThree Remainder
  decide +kernel

theorem heptad_inventory (len : X.card = 11) (split : Blocks (X + bag heptad)) :
    (∃ x, X = bag (Seventh.fourSeven x)) ∨
    (∃ x, X = bag (Seventh.threePairs x)) ∨
    (∃ x, X = bag (Seventh.longOne x)) ∨
    (∃ x, X = bag (Seventh.longLeft x)) ∨
    (∃ x, X = bag (Seventh.longRight x)) := by
  obtain ⟨a, b, c, sel, Y, tail, eq⟩ := select_three split
  have size := congrArg Multiset.card eq
  rw [Multiset.card_add, Multiset.card_add, bag_card, len] at size
  rw [len] at sel
  rcases heptad_choices a b c sel with
    ⟨rfl, rfl, rfl, count⟩ |
    ⟨rfl, rfl, rfl, count⟩ |
    ⟨rfl, rfl, rfl, count⟩ |
    ⟨rfl, rfl, rfl, count⟩ |
    ⟨rfl, rfl, rfl, count⟩
  · obtain ⟨x, rfl⟩ := tail.five (by omega)
    right
    left
    refine ⟨x, ?_⟩
    have test : ∀ (x : Fin (21 + 1)),
        threePart 1 1 1 + block 5 x =
          bag (Seventh.threePairs x) + bag heptad := by
      decide +kernel
    exact add_right_cancel (eq.trans (test x))
  · obtain ⟨x, rfl⟩ := tail.three (by omega)
    right
    right
    right
    right
    refine ⟨x, ?_⟩
    have test : ∀ (x : Fin (35 + 1)),
        threePart 1 1 2 + block 3 x =
          bag (Seventh.longRight x) + bag heptad := by
      decide +kernel
    exact add_right_cancel (eq.trans (test x))
  · obtain ⟨x, rfl⟩ := tail.three (by omega)
    right
    right
    right
    left
    refine ⟨x, ?_⟩
    have test : ∀ (x : Fin (35 + 1)),
        threePart 1 2 1 + block 3 x =
          bag (Seventh.longLeft x) + bag heptad := by
      decide +kernel
    exact add_right_cancel (eq.trans (test x))
  · obtain ⟨x, rfl⟩ := tail.three (by omega)
    right
    right
    left
    refine ⟨x, ?_⟩
    have test : ∀ (x : Fin (35 + 1)),
        threePart 2 1 1 + block 3 x =
          bag (Seventh.longOne x) + bag heptad := by
      decide +kernel
    exact add_right_cancel (eq.trans (test x))
  · obtain ⟨x, rfl⟩ := tail.seven (by omega)
    left
    refine ⟨x, ?_⟩
    have test : ∀ (x : Fin (15 + 1)),
        threePart 3 0 0 + block 7 x =
          bag (Seventh.fourSeven x) + bag heptad := by
      decide +kernel
    exact add_right_cancel (eq.trans (test x))

private theorem rest_choices : ∀ a b c d, SelectFour 11 rest a b c d →
    (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ (fourPart rest a b c d).card = 12) ∨
    (a = 1 ∧ b = 2 ∧ c = 3 ∧ d = 0 ∧ (fourPart rest a b c d).card = 15) ∨
    (a = 1 ∧ b = 3 ∧ c = 0 ∧ d = 0 ∧ (fourPart rest a b c d).card = 10) ∨
    (a = 2 ∧ b = 1 ∧ c = 3 ∧ d = 0 ∧ (fourPart rest a b c d).card = 15) ∨
    (a = 2 ∧ b = 3 ∧ c = 0 ∧ d = 0 ∧ (fourPart rest a b c d).card = 12) ∨
    (a = 3 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ (fourPart rest a b c d).card = 7) := by
  unfold SelectFour Remainder
  decide +kernel

theorem rest_inventory (len : X.card = 11) (split : Blocks (X + bag rest)) :
    (∃ x, ∃ y, X = bag (Seventh.threeEight x y)) ∨
    (∃ x, X = bag (Seventh.fourPairs x)) := by
  obtain ⟨a, b, c, d, sel, Y, tail, eq⟩ := select_four (by decide) split
  have size := congrArg Multiset.card eq
  rw [Multiset.card_add, Multiset.card_add, bag_card, len] at size
  rw [len] at sel
  rcases rest_choices a b c d sel with
    ⟨rfl, rfl, rfl, rfl, count⟩ |
    ⟨rfl, rfl, rfl, rfl, count⟩ |
    ⟨rfl, rfl, rfl, rfl, count⟩ |
    ⟨rfl, rfl, rfl, rfl, count⟩ |
    ⟨rfl, rfl, rfl, rfl, count⟩ |
    ⟨rfl, rfl, rfl, rfl, count⟩
  · obtain ⟨x, rfl⟩ := tail.three (by omega)
    right
    refine ⟨x, ?_⟩
    have test : ∀ (x : Fin (35 + 1)),
        fourPart rest 1 1 1 1 + block 3 x =
          bag (Seventh.fourPairs x) + bag rest := by
      decide +kernel
    exact add_right_cancel (eq.trans (test x))
  · obtain rfl : Y = 0 := Multiset.card_eq_zero.mp (by omega)
    left
    refine ⟨30, 18, ?_⟩
    have test :
        fourPart rest 1 2 3 0 + 0 =
          bag (Seventh.threeEight 30 18) + bag rest := by
      decide +kernel
    exact add_right_cancel (eq.trans test)
  · obtain ⟨x, rfl⟩ := tail.five (by omega)
    left
    refine ⟨30, x, ?_⟩
    have test : ∀ (x : Fin (21 + 1)),
        fourPart rest 1 3 0 0 + block 5 x =
          bag (Seventh.threeEight 30 x) + bag rest := by
      decide +kernel
    exact add_right_cancel (eq.trans (test x))
  · obtain rfl : Y = 0 := Multiset.card_eq_zero.mp (by omega)
    left
    refine ⟨25, 9, ?_⟩
    have test :
        fourPart rest 2 1 3 0 + 0 =
          bag (Seventh.threeEight 25 9) + bag rest := by
      decide +kernel
    exact add_right_cancel (eq.trans test)
  · obtain ⟨x, rfl⟩ := tail.three (by omega)
    left
    refine ⟨x, 9, ?_⟩
    have test : ∀ (x : Fin (35 + 1)),
        fourPart rest 2 3 0 0 + block 3 x =
          bag (Seventh.threeEight x 9) + bag rest := by
      decide +kernel
    exact add_right_cancel (eq.trans (test x))
  · obtain ⟨x, y, rfl⟩ := tail.eight (by omega)
    left
    refine ⟨x, y, ?_⟩
    have test : ∀ (x : Fin (35 + 1)) (y : Fin (21 + 1)),
        fourPart rest 3 0 0 0 + (block 3 x + block 5 y) =
          bag (Seventh.threeEight x y) + bag rest := by
      intro x
      fin_cases x <;> decide +kernel
    exact add_right_cancel (eq.trans (test x y))

private theorem fifteen_choices : ∀ a b c d, SelectFour 11 fifteen a b c d →
    (a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 1 ∧ (fourPart fifteen a b c d).card = 9) ∨
    (a = 1 ∧ b = 0 ∧ c = 2 ∧ d = 0 ∧ (fourPart fifteen a b c d).card = 8) ∨
    (a = 1 ∧ b = 0 ∧ c = 3 ∧ d = 2 ∧ (fourPart fifteen a b c d).card = 15) ∨
    (a = 2 ∧ b = 1 ∧ c = 0 ∧ d = 0 ∧ (fourPart fifteen a b c d).card = 8) ∨
    (a = 2 ∧ b = 2 ∧ c = 0 ∧ d = 0 ∧ (fourPart fifteen a b c d).card = 10) ∨
    (a = 2 ∧ b = 3 ∧ c = 0 ∧ d = 0 ∧ (fourPart fifteen a b c d).card = 12) ∨
    (a = 3 ∧ b = 1 ∧ c = 2 ∧ d = 0 ∧ (fourPart fifteen a b c d).card = 15) := by
  unfold SelectFour Remainder
  decide +kernel

theorem fifteen_inventory (len : X.card = 11) (split : Blocks (X + bag fifteen)) :
    (∃ x, ∃ y, X = bag (Fifteenth.twoFree x y)) ∨
    (∃ x, X = bag (Fifteenth.freeFive x)) ∨
    (∃ x, X = bag (Fifteenth.freeSeven x)) ∨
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
    ⟨rfl, rfl, rfl, rfl, count⟩ |
    ⟨rfl, rfl, rfl, rfl, count⟩ |
    ⟨rfl, rfl, rfl, rfl, count⟩
  · obtain ⟨x, y, rfl⟩ := tail.six (by omega)
    left
    refine ⟨x, y, ?_⟩
    have test : ∀ (x : Fin (35 + 1)) (y : Fin (35 + 1)),
        fourPart fifteen 1 0 1 1 + (block 3 x + block 3 y) =
          bag (Fifteenth.twoFree x y) + bag fifteen := by
      intro x
      fin_cases x <;> decide +kernel
    exact add_right_cancel (eq.trans (test x y))
  · obtain ⟨x, rfl⟩ := tail.seven (by omega)
    right
    right
    left
    refine ⟨x, ?_⟩
    have test : ∀ (x : Fin (15 + 1)),
        fourPart fifteen 1 0 2 0 + block 7 x =
          bag (Fifteenth.freeSeven x) + bag fifteen := by
      decide +kernel
    exact add_right_cancel (eq.trans (test x))
  · obtain rfl : Y = 0 := Multiset.card_eq_zero.mp (by omega)
    right
    right
    left
    refine ⟨6, ?_⟩
    have test :
        fourPart fifteen 1 0 3 2 + 0 =
          bag (Fifteenth.freeSeven 6) + bag fifteen := by
      decide +kernel
    exact add_right_cancel (eq.trans test)
  · obtain ⟨x, rfl⟩ := tail.seven (by omega)
    right
    right
    left
    refine ⟨x, ?_⟩
    have test : ∀ (x : Fin (15 + 1)),
        fourPart fifteen 2 1 0 0 + block 7 x =
          bag (Fifteenth.freeSeven x) + bag fifteen := by
      decide +kernel
    exact add_right_cancel (eq.trans (test x))
  · obtain ⟨x, rfl⟩ := tail.five (by omega)
    right
    left
    refine ⟨x, ?_⟩
    have test : ∀ (x : Fin (21 + 1)),
        fourPart fifteen 2 2 0 0 + block 5 x =
          bag (Fifteenth.freeFive x) + bag fifteen := by
      decide +kernel
    exact add_right_cancel (eq.trans (test x))
  · obtain ⟨x, rfl⟩ := tail.three (by omega)
    right
    right
    right
    refine ⟨x, ?_⟩
    have test : ∀ (x : Fin (35 + 1)),
        fourPart fifteen 2 3 0 0 + block 3 x =
          bag (Fifteenth.freeThree x) + bag fifteen := by
      decide +kernel
    exact add_right_cancel (eq.trans (test x))
  · obtain rfl : Y = 0 := Multiset.card_eq_zero.mp (by omega)
    right
    right
    left
    refine ⟨0, ?_⟩
    have test :
        fourPart fifteen 3 1 2 0 + 0 =
          bag (Fifteenth.freeSeven 0) + bag fifteen := by
      decide +kernel
    exact add_right_cancel (eq.trans test)

end ConductorDescent.SmallNorm.Time.Eleven
