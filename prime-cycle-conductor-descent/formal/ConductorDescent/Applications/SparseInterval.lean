module

public import ConductorDescent.Applications.SparseWindow
public import ConductorDescent.Applications.UnequalTen

/-!
# Joining certified intervals

Adjacent certified intervals use the same numbers of available
and common sites. Their certificates may be chosen separately.
-/

public section

namespace ConductorDescent.SparseRows

/-- Every signed support in this interval has a checked covering range. -/
@[expose]
def Region (a w n k : ℕ) : Prop :=
  ∀ i, a ≤ i → i < a + w → ∃ b d p, i = b + p ∧ p < d ∧ Closed b d n k

variable {a w n k v : ℕ}

theorem Closed.region (h : Closed a w n k) : Region a w n k := by
  intro i hi ht
  exact ⟨a, w, i - a, by omega, by omega, h⟩

theorem Region.join (h : Region a w n k) (g : Region (a + w) v n k) : Region a (w + v) n k := by
  intro i hi ht
  by_cases he : i < a + w
  · exact h i hi he
  exact g i (by omega) (by omega)

/-- The nonsymmetric signed supports with known common intersection size. -/
@[expose]
def outside (k : ℕ) :=
  Unequal.addresses (15 - k) (5 - k) &&&
    (DigitCheck.mask 124000 ^^^ Unequal.fixed)

/-- A verified region containing all nonsymmetric supports at this size. -/
@[expose]
def Complete (k : ℕ) : Prop :=
  ∃ a w, outside k = DigitCheck.mask w <<< a ∧ Region a w (4 + 2 * k) k

end ConductorDescent.SparseRows
