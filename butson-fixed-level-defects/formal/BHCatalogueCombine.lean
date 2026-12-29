module

public import BHCatalogueCase
import BHCatalogueRanks
import BHCatalogueLevel
import BHCatalogueUnpack

/-! Pass from the independent finite certificates to the literal matrix
and both dephased dimensions of a single record. -/

public section

namespace BHCatalogue

/-- The same exponent table and the same two numbers occur in the physical
claim and in both verified certificates. -/
theorem combine {a : Entry} (q : CheckedQ a) (r : CheckedR a) : Valid a := by
  obtain ⟨_, _, rat⟩ := q
  obtain ⟨⟨balance, axes, level, order, gap, strict⟩, _, _, real⟩ := r
  obtain ⟨_, rq⟩ := rat.pivot_rat
  obtain ⟨_, rr⟩ := real.pivot_real
  refine ⟨hadamard_of_balanced balance, ?_, ?_, ?_, exact_level axes level,
    real_rank rr, rat_rank rq, order, gap, strict⟩
  · intro i
    simp [Entry.array, axes.1]
  · intro j
    simp [Entry.array, axes.2]
  · intro i j
    rw [Entry.array, Matrix.of_apply, ← pow_mul, primitive.pow_eq_one_iff_dvd]
    exact dvd_mul_left _ _

end BHCatalogue
