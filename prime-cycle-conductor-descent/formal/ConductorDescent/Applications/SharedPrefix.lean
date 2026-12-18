module

public import ConductorDescent.Basic.BitColumns
public import ConductorDescent.Applications.SoloPositions

/-!
# Choosing signs shared by several equations

The selected positions are numbered by their running count.
A column of flags specifies the same positions in each copy of
the system. Only the first d selected positions are shared.
-/

public section

namespace ConductorDescent.SharedSigns

open DigitCheck

open Solo (count pos)
open OddCatalog (small small_eq)

/-- A running count with a separate column for each possible value. -/
@[expose]
def prefixCount (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, j => if j = 0 then DigitCheck.mask w else 0
  | n + 1, j =>
    let c := small (prefixCount w f n)
    choose (f n) (if j = 0 then 0 else c (j - 1)) (c j)

/-- Marks the position of one selected sign. -/
@[expose]
def slot (w : ℕ) (f : ℕ → ℕ) (j i : ℕ) : ℕ :=
  f i &&& prefixCount w f i j

/-- The first d selected positions. -/
@[expose]
def taken (w d : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  Plane.anyBit (fun j => slot w f j i) d

variable {w p i d : ℕ} {f : ℕ → ℕ}

theorem prefix_bit (hp : p < w) (n j : ℕ) :
    (prefixCount w f n j).testBit p = true ↔ count (maskColumn f p) n = j := by
  induction n generalizing j with
  | zero =>
    by_cases h : j = 0 <;> simp [prefixCount, count, h, mask_bit hp, Ne.symm]
  | succ n ih =>
    rw [prefixCount, choose_bit, count, maskColumn]
    cases he : (f n).testBit p <;> cases j <;> simp [small_eq, ih]

theorem slot_bit (hp : p < w) (j i : ℕ) :
    (slot w f j i).testBit p = true ↔
      maskColumn f p i = true ∧ count (maskColumn f p) i = j := by
  rw [slot, Nat.testBit_and, Bool.and_eq_true, prefix_bit hp]
  rfl

theorem taken_bit (hp : p < w) :
    (taken w d f i).testBit p = true ↔
      maskColumn f p i = true ∧ count (maskColumn f p) i < d := by
  rw [taken, Plane.anyBit_iff]
  constructor
  · rintro ⟨j, hj, hs⟩
    obtain ⟨he, h⟩ := (slot_bit hp _ _).mp hs
    exact ⟨he, h.symm ▸ hj⟩
  rintro ⟨he, h⟩
  exact ⟨_, h, (slot_bit hp _ _).mpr ⟨he, rfl⟩⟩

/-- Sign sequence in slot order. The unused entries are harmless. -/
@[expose]
def selected (m : ℕ → Bool) (x : Word) (j : ℕ) := x (pos m j 58)

theorem selected_eq (hi : i < 58) {m : ℕ → Bool} (hm : m i = true) (x : Word) :
    selected m x (count m i) = x i := by
  rw [selected, Solo.pos_count hi hm]

end ConductorDescent.SharedSigns
