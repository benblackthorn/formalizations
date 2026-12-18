module

public import ConductorDescent.Applications.FoldedWindow
public import ConductorDescent.Applications.UnequalTen

/-!
# Joining intervals with prescribed lower size

At intersection size k, the available sites number 4+2k.
A lower choice of size j identifies the corresponding test.
-/

public section

namespace ConductorDescent.Folded

open Triples OddCatalog

/-- An interval admitting a checked block at every position. -/
@[expose]
def Region (a w m j k : ℕ) : Prop :=
  ∀ i, a ≤ i → i < a + w → ∃ b d p, i = b + p ∧ p < d ∧ Closed b d m j k

variable {a w m j k v : ℕ}

theorem Closed.region (h : Closed a w m j k) : Region a w m j k := by
  intro i hi ht
  exact ⟨a, w, i - a, by omega, by omega, h⟩

theorem Region.join (h : Region a w m j k) (g : Region (a + w) v m j k) :
    Region a (w + v) m j k := by
  intro i hi ht
  by_cases he : i < a + w
  · exact h i hi he
  exact g i (by omega) (by omega)

/-- Signed supports with a fixed anchor and intersection size k. -/
@[expose]
def inside (k : ℕ) :=
  Unequal.addresses (15 - k) (5 - k) &&& Unequal.fixed

/-- Every recorded support at this size and orientation is covered. -/
@[expose]
def Complete (j k : ℕ) : Prop :=
  inside k = 0 ∨ ∃ a w, inside k = DigitCheck.mask w <<< a ∧ Region a w (2 + k) j k

end ConductorDescent.Folded
