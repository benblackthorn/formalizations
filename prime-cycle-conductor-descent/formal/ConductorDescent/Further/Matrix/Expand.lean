module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Expanding just the mixed rows

Each mixed row has two pieces, one for each column block. Decide which
piece to keep in each row and sum the determinants over these choices.
-/

public section

namespace ConductorDescent.Further.Minors

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Keep the left vector on the rows in s, the right vector elsewhere. -/
@[expose]
def picked (L R : Matrix ι ι ℤ) (s : Finset ι) : Matrix ι ι ℤ :=
  Matrix.of fun i => if i ∈ s then L i else R i

/-- Rows in c have yet to be expanded. -/
@[expose]
def mixed (L R : Matrix ι ι ℤ) (c s : Finset ι) : Matrix ι ι ℤ :=
  Matrix.of fun i => if i ∈ c then R i + L i else picked L R s i

private theorem expand_one (L R : Matrix ι ι ℤ) (c s : Finset ι)
    (i : ι) (hc : i ∉ c) (hs : i ∉ s) :
    (mixed L R (insert i c) s).det =
      (mixed L R c s).det + (mixed L R c (insert i s)).det := by
  let A := mixed L R (insert i c) s
  have both : R i + L i = A i := by funext j; simp [A, mixed]
  have left : A.updateRow i (L i) = mixed L R c (insert i s) := by
    ext j k
    by_cases e : j = i
    · subst j
      simp [updateRow_apply, mixed, picked, hc]
    by_cases hj : j ∈ c <;> simp [A, updateRow_apply, mixed, picked, e, hj]
  have right : A.updateRow i (R i) = mixed L R c s := by
    ext j k
    by_cases e : j = i
    · subst j
      simp [updateRow_apply, mixed, picked, hc, hs]
    simp [A, updateRow_apply, mixed, picked, e]
  have h := det_updateRow_add A i (R i) (L i)
  rw [both, updateRow_eq_self, left, right] at h
  exact h

theorem expand (L R : Matrix ι ι ℤ) (c s : Finset ι) (disj : Disjoint c s) :
    (mixed L R c s).det = ∑ t ∈ c.powerset, (picked L R (s ∪ t)).det := by
  induction c using Finset.induction_on generalizing s with
  | empty =>
    have h : mixed L R ∅ s = picked L R s := by ext; simp [mixed]
    simp [h]
  | @insert i c hc ih =>
    rw [Finset.disjoint_insert_left] at disj
    have d : Disjoint c (insert i s) := Finset.disjoint_insert_right.mpr ⟨hc, disj.2⟩
    rw [expand_one L R c s i hc disj.1, ih s disj.2, ih _ d, Finset.sum_powerset_insert hc]
    simp [Finset.insert_union, Finset.union_insert]

end ConductorDescent.Further.Minors
