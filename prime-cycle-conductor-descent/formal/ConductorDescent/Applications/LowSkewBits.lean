module

public import ConductorDescent.Applications.LowDirections

/-!
# Locating the first nonzero digit skew

It suffices to read the two bins at digits one and two because
the other nonzero values have the opposite signs. Test each
possible first lag, requiring vanishing skews at preceding lags.
-/

public section

namespace ConductorDescent.Nineteen.Low.Check

open OddCatalog Nineteen.Columns SignedKeys

/-- Test that the digit skew is multiplication by a at lag i plus one. -/
@[expose]
def atLag (b : Bank) (i a : ℕ) :=
  difference b (i+1) 1 a &&& difference b (i+1) 2 (2*a)

/-- Test every skew preceding the one at index n. -/
@[expose]
def before (b : Bank) (n : ℕ) := every (fun j => atLag b j 0) n

/-- Test each possible first nonzero skew. -/
@[expose]
def prompt (b : Bank) :=
  Plane.anyBit (fun i => atLag b i 1 &&& before b i) 9

variable {b : Bank} {i : ℕ}

private theorem diagonal (u : Word) (t : ZMod 19) (a : ZMod 5) :
    (skew u t 1 = a ∧ skew u t 2 = 2*a) ↔ ∀ d, skew u t d = d*a := by
  constructor
  · rintro ⟨h₁, h₂⟩ d
    have he : ∀ z : ZMod 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = -2 ∨ z = -1 := by decide
    have hn (x : ZMod 5) : skew u t (-x) = -skew u t x := by
      rw [skew, skew, neg_neg, neg_sub]
    rcases he d with rfl | rfl | rfl | rfl | rfl
    · rw [skew, neg_zero, sub_self, zero_mul]
    · rw [h₁, one_mul]
    · exact h₂
    · rw [hn, h₂, neg_mul]
    rw [hn, h₁, neg_mul, one_mul]
  exact fun h => ⟨by rw [h 1, one_mul], h 2⟩

theorem lag_bit (h : Valid b i) (j a : ℕ) :
    (atLag b j a).testBit i = true ↔ ∀ d, skew (row b i) (↑j+1) d = d*a := by
  rw [atLag, Nat.testBit_and, Bool.and_eq_true, difference_bit h (by decide),
    difference_bit h (by decide)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, diagonal]

theorem before_bit (h : Valid b i) (n : ℕ) :
    (before b n).testBit i = true ↔ ∀ j < n, ∀ d, skew (row b i) (↑j+1) d = 0 := by
  rw [before, every_bit h.1]
  simp only [lag_bit h, Nat.cast_zero, mul_zero]

theorem prompt_bit (h : Valid b i) : (prompt b).testBit i = true ↔ Prompt (row b i) := by
  simp only [prompt, Plane.anyBit_iff, Nat.testBit_and, Bool.and_eq_true, lag_bit h,
    Nat.cast_one, mul_one, before_bit h, Prompt]

end ConductorDescent.Nineteen.Low.Check
