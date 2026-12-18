module

public import ConductorDescent.Applications.RowDilation

/-!
# Normalizing the centered exponents

For each nonzero multiplier modulo 25 the common factor with 125
is one or five. Every centered multiple is divisible by this factor.
After division it is still a unit modulo five at every unit input.
-/

public section

namespace ConductorDescent.Motion

/-- The common factor of a multiplier with the original conductor. -/
@[expose]
def factor (d : ℕ) : ℕ := d.gcd 125

/-- A centered height after removing the common factor. -/
@[expose]
def height (d i : ℕ) : ℤ := Dilation.center 25 (i * d) / factor d

theorem digit_shape {d i : ℕ} (hd : 0 < d) (hl : d < 25) (hi : i < 25) :
    (factor d = 1 ∨ factor d = 5) ∧
      (factor d : ℤ) * height d i = Dilation.center 25 (i * d) ∧
      |height d i| ≤ ((12 / factor d : ℕ) : ℤ) ∧
      (¬5 ∣ i → ¬(5 : ℤ) ∣ height d i) := by
  have h : ∀ a b : Fin 25, 0 < a.val →
      (factor a.val = 1 ∨ factor a.val = 5) ∧
      (factor a.val : ℤ) * height a.val b.val = Dilation.center 25 (b.val * a.val) ∧
      |height a.val b.val| ≤ ((12 / factor a.val : ℕ) : ℤ) ∧
      (¬5 ∣ b.val → ¬(5 : ℤ) ∣ height a.val b.val) := by decide +kernel
  exact h ⟨d, hl⟩ ⟨i, hi⟩ hd

end ConductorDescent.Motion
