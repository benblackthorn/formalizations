module

public import Order25LinesRowTag
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Combine row permutation types with affine fibre types and verify their multiplicities. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical

open LegendrePairs.Order25.FourByFour (Row Slot rows slots hit Typed)
open Order25.RowIncidence.Geometry (Aff sizes)

/-- Classify an affine fibre permutation by its slope and, for slope one, its offset. -/
@[expose]
def slotTag (a : Aff) : Slot :=
  if a.1.val = 1 then (if a.2 = 0 then .id else .translation)
  else if a.1.val = -1 then .neg else .fourth

/-- Only the twenty affine keys; no chart, offset or row enumeration. -/
theorem key_mass (t : Slot) :
    (∑ a : Aff, if slotTag a = t then 1 else 0) = slots t := by
  cases t <;> decide

/-- The cycle type of the row component used in the fixed-point sum. -/
@[expose]
noncomputable def rowAt (g : Gamma) := rowTag g.1
/-- The affine permutation type of the fibre component in the fixed-point sum. -/
@[expose]
def keyAt (g : Gamma) := slotTag g.2

theorem actor_typed : Typed rowAt keyAt := by
  intro i t
  change (∑ g : Perm5 × Aff, hit (rowTag g.1) (slotTag g.2) i t) = rows i * slots t
  rw [Fintype.sum_prod_type,← row_mass,← key_mass]
  unfold rowMass
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro r _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro a _
  by_cases hr : rowTag r = i <;> by_cases ht : slotTag a = t <;> simp [hit,hr,ht]

end LegendrePairs.Order25.Lines.Orbit
