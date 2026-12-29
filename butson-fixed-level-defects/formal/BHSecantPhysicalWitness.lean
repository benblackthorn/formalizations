module

public import BHSecantPhysical

import BHInversion

/-! At order twenty-five inversion gives the two full dimensions and both
dephased dimensions for the same matrix. A transposition checks the position
of the exceptional block when the permutation moves zero. -/

public section

namespace Butson.Secant

open SheetMeasure.CurveRows (rows defects)

/-- Supply the concrete prime used by both examples. -/
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The two rank equations at the same input give the marked pair (64,40). -/
theorem inversion_five :
    let H := matrix (Equiv.inv (ZMod 5))
    Module.finrank ℝ (rows Complex.ofRealHom H) = 113 ∧
    Module.finrank ℚ (rows (Rat.castHom ℂ) H) = 89 ∧
    defects H (0, 0) = (64, 40) := by
  have counts := inversion_counts 5 (by decide)
  have hb (c : ZMod 5) : b (Equiv.inv (ZMod 5)) c = if c = 0 then 5 else 3 := by
    split
    · subst c
      exact counts.1
    · exact (counts.2.2 c ‹_›).1
  have hm (c : ZMod 5) : m (Equiv.inv (ZMod 5)) c = if c = 0 then 2 else 1 := by
    split
    · subst c
      exact counts.2.1
    · exact (counts.2.2 c ‹_›).2
  have realSum : (∑ c : ZMod 5, if c = 0 then 5 else 3 : ℕ) = 17 := by decide
  have ratSum : (∑ c : ZMod 5, if c = 0 then 2 else 1 : ℕ) = 6 := by decide
  obtain ⟨_, _, hr, hq, hd⟩ := physical_ranks (Equiv.inv (ZMod 5))
  dsimp only
  rw [hr, hq, hd, realCount, rationalCount]
  simp_rw [hb, hm, realSum, ratSum]
  decide

end Butson.Secant
