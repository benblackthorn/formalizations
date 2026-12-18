module

public import ConductorDescent.Further.Matrix.Edges

/-!
# A block with edges and comparisons

Expand only the rows comparing two edges. The other rows include individual
incidences and the extra coordinate rows used to make the matrix square.
-/

public section

namespace ConductorDescent.Further.Minors

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- An incidence row, or a sum of two incidence rows when `two` holds. -/
@[expose]
def RowCost (two : Prop) (u : ι → ℤ) : Prop :=
  Edge u ∨ (two ∧ ∃ v w, Edge v ∧ Edge w ∧ u = v + w)

private theorem remove_one (A : Matrix ι ι ℤ) (i : ι) (s : Finset ι)
    (rows : ∀ j, RowCost (j ∈ insert i s) (A j)) (u : ι → ℤ) (hu : Edge u) :
    ∀ j, RowCost (j ∈ s) (A.updateRow i u j) := by
  intro j
  by_cases eq : j = i
  · subst j
    exact Or.inl (by simpa using hu)
  rw [updateRow_ne eq]
  simpa [eq, RowCost] using rows j

theorem mono_bound (s : Finset ι) (A : Matrix ι ι ℤ)
    (rows : ∀ j, RowCost (j ∈ s) (A j)) : |A.det| ≤ 2 ^ s.card := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    simpa using edge_bound A (fun i => by simpa [RowCost] using rows i)
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, pow_succ, mul_two]
    rcases rows i with edge | ⟨_, v, w, hv, hw, eq⟩
    · have smaller := ih _ (remove_one A i s rows (A i) edge)
      rw [updateRow_eq_self] at smaller
      exact smaller.trans (le_add_of_nonneg_right (by positivity))
    · have split := det_updateRow_add A i v w
      rw [← eq, updateRow_eq_self] at split
      rw [split]
      exact (abs_add_le _ _).trans (add_le_add
        (ih _ (remove_one A i s rows v hv)) (ih _ (remove_one A i s rows w hw)))

end ConductorDescent.Further.Minors
