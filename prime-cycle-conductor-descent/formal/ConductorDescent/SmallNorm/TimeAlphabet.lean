module

public import ConductorDescent.SmallNorm.Separation
public import Mathlib.Data.Fin.VecNotation

/-!
# The two lists of marks in coordinates

The seventh-root triple is used for either sign. The four remaining
seventh roots have opposite sum. The other marks represent the
factor from the fifteenth roots.
-/

public section

namespace ConductorDescent.SmallNorm.Time

/-- The seventh-root difference triple. -/
@[expose]
def heptad : Fin 3 → ℕ := ![0, 15, 45]

/-- The short completion in the group of fifteenth roots. -/
@[expose]
def fifteen : Fin 4 → ℕ := ![0, 70, 21, 84]

/-- The code for a free cycle with step s. The last offset
places it outside the base. -/
@[expose]
def free {s : ℕ} (x : Fin (s + 1)) (j : ℕ) : ℕ :=
  if x.val < s then x.val + s * j else 105

end ConductorDescent.SmallNorm.Time
