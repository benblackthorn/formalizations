module

public import Order25LinesKeyTag
import Order25LinesConjugate

/-! Reduce the orbit average to four families of fixed counts. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical

open LegendrePairs.Order25.FourByFour (Row grid fixed)
open Order25.RowIncidence.Geometry (Aff)

/-- Scores are required on the actual ordered keys, not on chosen
    names for conjugacy types of affine maps. -/
@[expose]
def Scores (r : Perm5) (i : Row) : Prop :=
  ∀ a : Aff, fixed act (r,a) = grid 5 i (slotTag a)

theorem distribute
    (e : Scores (Equiv.refl _) .id)
    (m : Scores mirror .twoTwo)
    (d : Scores twice .four)
    (u : Scores advance .five) (g : Gamma) :
    fixed act g = grid 5 (rowAt g) (keyAt g) := by
  rcases g with ⟨r,a⟩
  change fixed act (r,a) = grid 5 (rowTag r) (slotTag a)
  rcases row_tests r with ⟨re,rm,rd,ru,_⟩
  cases h : rowTag r
  · rw [re.mp h]
    exact e a
  · obtain ⟨j,hj⟩ := rm.mp h
    exact (fixed_row r mirror j a hj).trans (m a)
  · obtain ⟨j,hj⟩ := rd.mp h
    exact (fixed_row r twice j a hj).trans (d a)
  · obtain ⟨j,hj⟩ := ru.mp h
    exact (fixed_row r advance j a hj).trans (u a)
  · exact tagged_zero r a h

/-- Reduce the symbolic average to the four families of fixed counts for the same affine keys.
-/
theorem from_scores
    (e : Scores (Equiv.refl _) .id)
    (m : Scores mirror .twoTwo)
    (d : Scores twice .four)
    (u : Scores advance .five) :
    Fintype.card Classes = 284041 :=
  FourByFour.from_actors act q onto same right rowAt keyAt actor_typed
    (distribute e m d u)

end LegendrePairs.Order25.Lines.Orbit
