module

public import ConductorDescent.Applications.PentagonLags
public import ConductorDescent.Applications.PentagonSignMap

/-!
# Conditions on the digit inventories

A parity array stores the inventory of its row. Purity and
transport of the differences both depend only on the set of
digits that occur.
-/

public section

namespace ConductorDescent.Pentagon

/-- The multiset of digits present on a row. -/
abbrev Stock (q : ℕ) := Digit q → ℕ

variable {q m : ℕ}

/-- The physical inventory of all time columns combined. -/
@[expose]
def stock [NeZero m] (F : Frame q m) : Stock q := fun d => ∑ j, F j d

/-- A completed inventory is constant on each pentagon. -/
@[expose]
def Entire (a : Stock q) : Prop :=
  ∀ d e, 5*d = 5*e → a d + mark d = a e + mark e

/-- Only the distinguished label is represented. -/
@[expose]
def Plain (a : Stock q) : Prop := ∀ d, 0 < a d → 5*d = 0

/-- The pair has no isolated digit away from the distinguished label. -/
@[expose]
def Thick (a b : Stock q) : Prop :=
  ∀ d, 5*d ≠ 0 → a d + b d + (a (-d) + b (-d)) ≠ 1

/-- The sign map carries differences on this support. -/
@[expose]
def Carries (k : Digit 5) (a : Stock 5) : Prop :=
  ∀ x y, 0 < a x → 0 < a y → signMap k (x-y) = signMap k x - signMap k y

/-- Neither sign map works on both rows. -/
@[expose]
def Blocked (a b : Stock 5) : Prop :=
  ∀ k : Digit 5, k = 1 ∨ k = 2 → ¬ (Carries k a ∧ Carries k b)

theorem positive_number (u : Word q) (d : Digit q) :
    0 < number u d ↔ ∃ i, u i = d := by
  rw [number, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_pos]
  simp [Finset.Nonempty]

theorem inventory_columns [NeZero m] (u : Word q) : stock (columns m u) = number u :=
  funext (sum_columns u)

theorem plain_iff (u : Word q) : Plain (number u) ↔ Pure u := by
  constructor
  · exact fun h i => h _ ((positive_number _ _).mpr ⟨i, rfl⟩)
  intro h d hd
  obtain ⟨i, rfl⟩ := (positive_number _ _).mp hd
  exact h i

theorem carries_iff (u : Word 5) (k : Digit 5) :
    Carries k (number u) ↔ Respects (signMap k) u := by
  constructor
  · intro h i j
    exact h _ _ ((positive_number _ _).mpr ⟨i, rfl⟩) ((positive_number _ _).mpr ⟨j, rfl⟩)
  intro h x y hx hy
  obtain ⟨i, rfl⟩ := (positive_number _ _).mp hx
  obtain ⟨j, rfl⟩ := (positive_number _ _).mp hy
  exact h i j

theorem blocked_iff (u v : Word 5) :
    Blocked (number u) (number v) ↔ Obstructed u v := by
  simp only [Blocked, Obstructed, carries_iff]

end ConductorDescent.Pentagon
