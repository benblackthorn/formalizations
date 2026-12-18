module

public import ConductorDescent.Applications.DifferenceBits
public import Mathlib.Data.Finset.Prod

/-!
# Difference sets and their bit representations

A column records the five differences against one point of the
second set. The bitwise union of the columns records the exact
support, ignoring multiplicities.
-/

public section

namespace ConductorDescent

/-- All directed time differences of two masks at length twenty-nine. -/
@[expose]
def differenceSet (S T : Finset (ZMod 29)) : Finset (ZMod 29) :=
  (S ×ˢ T).image fun p => p.1 - p.2

variable {S T : Finset (ZMod 29)}

theorem mem_differenceSet {d : ZMod 29} :
    d ∈ differenceSet S T ↔ ∃ y ∈ T, ∃ x ∈ S, x - y = d := by
  constructor
  · intro h
    obtain ⟨⟨x, y⟩, hh, rfl⟩ := Finset.mem_image.mp h
    exact ⟨y, (Finset.mem_product.mp hh).2, x, (Finset.mem_product.mp hh).1, rfl⟩
  · rintro ⟨y, hy, x, hx, rfl⟩
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩

namespace DifferenceTests

variable {M : ℕ} {x y z : ZMod 29}

/-- The set bits are exactly the values in the difference table. -/
@[expose]
def Records (M : ℕ) (S T : Finset (ZMod 29)) : Prop :=
  ∀ i : ℕ, M.testBit i = true ↔ ∃ b ∈ T, ∃ a ∈ S, (a - b).val = i

/-- The first set with its two extra points. -/
@[expose]
def firstRow (z x y : ZMod 29) : Finset (ZMod 29) := {0, 1, z} ∪ {x, y}

theorem diff_value (a b : ZMod 29) :
    (a - b).val = (a.val + 29 - b.val) % 29 := by
  rw [← ZMod.val_natCast, Nat.cast_sub (by have := b.val_lt; omega),
    Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]

private theorem column_bits (z x y b : ZMod 29) (i : ℕ) :
    (column z.val x.val y.val b.val).testBit i = true ↔
      ∃ a ∈ firstRow z x y, (a - b).val = i := by
  simp only [column, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq, firstRow, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    or_and_right, exists_or, exists_eq_left, diff_value, ZMod.val_zero,
    Nat.zero_add]
  change _ ↔ (((29 - b.val) % 29 = i ∨ (30 - b.val) % 29 = i ∨ _) ∨ _)
  tauto

theorem corners_exact (z x y : ZMod 29) :
    Records (corners z.val x.val y.val) (firstRow z x y) {0, 1, z} := by
  intro i
  simp only [corners, Nat.testBit_or, Bool.or_eq_true, Finset.mem_insert, Finset.mem_singleton,
    or_and_right, exists_or, exists_eq_left]
  rw [← column_bits, ← column_bits, ← column_bits, ZMod.val_zero,
    show (1 : ZMod 29).val = 1 from rfl, or_assoc]

theorem Records.extend (h : Records M (firstRow z x y) T) (b : ZMod 29) :
    Records (M ||| column z.val x.val y.val b.val) (firstRow z x y) (insert b T) := by
  intro i
  simp only [Nat.testBit_or, Bool.or_eq_true, h i, column_bits z x y b,
    Finset.mem_insert, or_and_right, exists_or, exists_eq_left]
  rw [or_comm]

theorem Records.small {n : ℕ} (h : Records M S T) (hl : (differenceSet S T).card ≤ n) :
    atMost n M = true := by
  apply atMost_of_card (S := (differenceSet S T).image ZMod.val) _
    (Finset.card_image_le.trans hl)
  intro i hi
  obtain ⟨b, hb, a, ha, rfl⟩ := (h i).mp hi
  exact Finset.mem_image.mpr ⟨_, mem_differenceSet.mpr ⟨b, hb, a, ha, rfl⟩, rfl⟩

theorem Records.arc (h : Records M S T) (hw : within M = true) :
    InArc (differenceSet S T) := by
  refine span_of_within (fun d hd => ?_) hw
  obtain ⟨b, hb, a, ha, rfl⟩ := mem_differenceSet.mp hd
  exact (h _).mpr ⟨b, hb, a, ha, rfl⟩

end DifferenceTests

end ConductorDescent
