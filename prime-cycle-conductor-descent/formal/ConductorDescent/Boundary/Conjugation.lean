module

public import ConductorDescent.Statements.Pairs

/-!
# Conjugation preserves the alphabet
-/

public section

namespace ConductorDescent.Boundary

theorem star_letter {k : ℕ} {z : ℂ} (hz : z ∈ roots k) : star z ∈ roots k := by
  change (star z) ^ k = 1
  rw [← star_pow, hz, star_one]

end ConductorDescent.Boundary
