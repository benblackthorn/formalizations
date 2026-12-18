module

public import ConductorDescent.SmallNorm.TenAlphabet
public import ConductorDescent.SmallNorm.ExceptionalCodes
import ConductorDescent.SmallNorm.ShortBlocks

/-!
# Marked inventories on ten sites

Select a full block through each new mark. There can be at most
two free triangles. For now all exterior letters carry the same
code. The cyclic order tests will also need their relative phases.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

variable {X : Multiset ℕ}

/-- The word matches the bag after exterior locations are marked. -/
@[expose]
def Inventory (f : Bool) (X : Multiset ℕ) : Prop :=
  ∃ W, Second f W ∧ X = bag (plain W)

private theorem sorted (x y : Fin 36) :
    ∃ a b : Fin 36, a ≤ b ∧ block 3 x + block 3 y = block 3 a + block 3 b := by
  rcases le_total x y with h | h
  · exact ⟨x, y, h, rfl⟩
  exact ⟨y, x, h, add_comm _ _⟩

private theorem two_triangles (x y : Fin 36)
    (eq : X + bag heptad = block 7 (0 : Fin 16) + (block 3 x + block 3 y)) :
    Inventory false X := by
  obtain ⟨a, b, le, e⟩ := sorted x y
  rw [e] at eq
  have test : ∀ u v : Fin 36,
      block 7 (0 : Fin 16) + (block 3 u + block 3 v) =
      bag (plain (double u v)) + bag heptad := by
    intro u
    fin_cases u <;> decide +kernel
  exact ⟨double a b, Or.inl ⟨a, b, le, rfl⟩, add_right_cancel (eq.trans (test a b))⟩

private theorem heptad_choices : ∀ a b c, SelectThree 10 a b c →
    (∃ i, threePart a b c = bag (plain (fixedSeventh i)) + bag heptad) ∨
    threePart a b c = block 7 (0 : Fin 16) ∨
    threePart a b c = block 7 (0 : Fin 16) + block 3 (0 : Fin 36) ∨
    threePart a b c = block 7 (0 : Fin 16) + (block 3 (0 : Fin 36) + block 3 (15 : Fin 36)) := by
  unfold SelectThree Remainder
  decide +kernel

theorem heptad_inventory (len : X.card = 10)
    (form : Blocks (X + bag heptad) ∨ ∃ j, X + bag heptad = exceptionalCodes j) :
    Inventory false X := by
  rcases form with split | ⟨j, eq⟩
  swap
  · have count := congrArg Multiset.card eq
    rw [Multiset.card_add, bag_card, len] at count
    have size : ∀ j, (exceptionalCodes j).card = 14 := by decide +kernel
    rw [size] at count
    contradiction
  obtain ⟨a, b, c, sel, Y, tail, eq⟩ := select_three split
  rw [len] at sel
  have size := congrArg Multiset.card eq
  rw [Multiset.card_add, Multiset.card_add, bag_card, len] at size
  rcases heptad_choices a b c sel with ⟨i, e⟩ | e | e | e
  · rw [e, Multiset.card_add, bag_card, bag_card] at size
    rw [Multiset.card_eq_zero.mp (show Y.card = 0 by omega), add_zero, e] at eq
    exact ⟨fixedSeventh i, Or.inr (Or.inr ⟨i, rfl⟩), add_right_cancel eq⟩
  · rw [e, block_card] at size
    obtain ⟨x, y, rfl⟩ := tail.six (by omega)
    rw [e] at eq
    exact two_triangles x y eq
  · rw [e, Multiset.card_add, block_card, block_card] at size
    obtain ⟨x, rfl⟩ := tail.three (by omega)
    rw [e, add_assoc] at eq
    exact two_triangles 0 x eq
  rw [e, Multiset.card_add, Multiset.card_add, block_card, block_card, block_card] at size
  rw [Multiset.card_eq_zero.mp (show Y.card = 0 by omega), add_zero, e] at eq
  exact two_triangles 0 15 eq

private theorem rest_choices : ∀ a b c d, SelectFour 10 rest a b c d →
    (∃ i, fourPart rest a b c d = bag (plain (fixedSeventh i)) + bag rest) ∨
    fourPart rest a b c d = block 7 (0 : Fin 16) := by
  unfold SelectFour Remainder
  decide +kernel

theorem rest_inventory (len : X.card = 10)
    (form : Blocks (X + bag rest) ∨ ∃ j, X + bag rest = exceptionalCodes j) :
    Inventory false X := by
  rcases form with split | ⟨j, eq⟩
  swap
  · have test : ∀ j, bag rest ≤ exceptionalCodes j →
        ∃ i, exceptionalCodes j = bag (plain (fixedSeventh i)) + bag rest := by
      decide +kernel
    obtain ⟨i, e⟩ := test j (by rw [← eq]; exact le_add_self)
    exact ⟨fixedSeventh i, Or.inr (Or.inr ⟨i, rfl⟩), add_right_cancel (eq.trans e)⟩
  obtain ⟨a, b, c, d, sel, Y, tail, eq⟩ := select_four (by decide) split
  rw [len] at sel
  have size := congrArg Multiset.card eq
  rw [Multiset.card_add, Multiset.card_add, bag_card, len] at size
  rcases rest_choices a b c d sel with ⟨i, e⟩ | e
  · rw [e, Multiset.card_add, bag_card, bag_card] at size
    rw [Multiset.card_eq_zero.mp (show Y.card = 0 by omega), add_zero, e] at eq
    exact ⟨fixedSeventh i, Or.inr (Or.inr ⟨i, rfl⟩), add_right_cancel eq⟩
  rw [e, block_card] at size
  obtain ⟨x, rfl⟩ := tail.seven (by omega)
  have test : ∀ x : Fin 16, block 7 (0 : Fin 16) + block 7 x = bag (plain (seven x)) + bag rest :=
    by decide +kernel
  rw [e, test] at eq
  exact ⟨seven x, Or.inr (Or.inl ⟨x, rfl⟩), add_right_cancel eq⟩

private theorem fifteen_choices : ∀ a b c d, SelectFour 10 fifteen a b c d →
    fourPart fifteen a b c d = fourPart fifteen 1 0 1 1 ∨
    fourPart fifteen a b c d = fourPart fifteen 1 0 1 2 ∨
    fourPart fifteen a b c d = fourPart fifteen 1 0 2 0 := by
  unfold SelectFour Remainder
  decide +kernel

theorem fifteen_inventory (len : X.card = 10)
    (form : Blocks (X + bag fifteen) ∨ ∃ j, X + bag fifteen = exceptionalCodes j) :
    Inventory true X := by
  rcases form with split | ⟨j, eq⟩
  swap
  · have test : ∀ j, bag fifteen ≤ exceptionalCodes j →
        ∃ i, exceptionalCodes j = bag (plain (fixedFifteenth i)) + bag fifteen := by
      decide +kernel
    obtain ⟨i, e⟩ := test j (by rw [← eq]; exact le_add_self)
    exact ⟨fixedFifteenth i, Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)), add_right_cancel (eq.trans e)⟩
  obtain ⟨a, b, c, d, sel, Y, tail, eq⟩ := select_four (by decide) split
  rw [len] at sel
  have size := congrArg Multiset.card eq
  rw [Multiset.card_add, Multiset.card_add, bag_card, len] at size
  rcases fifteen_choices a b c d sel with e | e | e
  · rw [e, show (fourPart fifteen 1 0 1 1).card = 9 by decide +kernel] at size
    obtain ⟨x, rfl⟩ := tail.five (by omega)
    have test : ∀ x : Fin 22,
        fourPart fifteen 1 0 1 1 + block 5 x = bag (plain (five x)) + bag fifteen := by
      decide +kernel
    rw [e, test] at eq
    exact ⟨five x, Or.inr (Or.inr (Or.inl ⟨x, rfl⟩)), add_right_cancel eq⟩
  · rw [e, show (fourPart fifteen 1 0 1 2).card = 11 by decide +kernel] at size
    obtain ⟨x, rfl⟩ := tail.three (by omega)
    have test : ∀ x : Fin 36,
        fourPart fifteen 1 0 1 2 + block 3 x = bag (plain (three x)) + bag fifteen := by
      decide +kernel
    rw [e, test] at eq
    exact ⟨three x, Or.inr (Or.inl ⟨x, rfl⟩), add_right_cancel eq⟩
  rw [e, show (fourPart fifteen 1 0 2 0).card = 8 by decide +kernel] at size
  obtain ⟨x, y, rfl⟩ := tail.six (by omega)
  obtain ⟨u, v, le, link⟩ := sorted x y
  have test : ∀ x y : Fin 36, fourPart fifteen 1 0 2 0 + (block 3 x + block 3 y) =
      bag (plain (triangles x y)) + bag fifteen := by
    intro x
    fin_cases x <;> decide +kernel
  rw [e, link, test] at eq
  exact ⟨triangles u v, Or.inl ⟨u, v, le, rfl⟩, add_right_cancel eq⟩

end ConductorDescent.SmallNorm.Time.Ten
