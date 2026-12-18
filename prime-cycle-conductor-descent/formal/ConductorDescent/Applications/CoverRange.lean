module

public import ConductorDescent.Applications.CoverTree
import ConductorDescent.Applications.DifferenceBits

/-!
# Ranges of normalized upper sites

The final two sites are ordered by their natural representatives.
Half-open intervals let the kernel check smaller batches while
the combining lemma enforces contiguous coverage.
-/

public section

namespace ConductorDescent.ThinProducts

open DifferenceTests

/-- Every admissible upper row with larger new site in this interval passes. -/
@[expose]
def Checked (z m a b : ℕ) : Prop :=
  ∀ y, a ≤ y → y < b → used z y = false →
    ∀ x, x < y → used z x = false → start z x y m = true

variable {z m a b c : ℕ}

theorem range (h : rows z m a (b - a) = true) : Checked z m a b := by
  intro y hy hy' hv x hx hu
  unfold rows at h
  have ht := below_at h (i := y - a) (by omega)
  simp only [Nat.add_sub_of_le hy, hv, Bool.false_or] at ht
  have hh := below_at ht hx
  rwa [hu, Bool.false_or] at hh

theorem Checked.append (h : Checked z m a b) (g : Checked z m b c) :
    Checked z m a c := by
  intro y hy hy'
  rcases lt_or_ge y b with hl | hl
  · exact h y hy hl
  exact g y hl hy'

end ConductorDescent.ThinProducts
