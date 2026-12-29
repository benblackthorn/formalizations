module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

public section

/- Algebra of a labelled projective log chart. The base R may itself be a parameter ring.
Inverse slots are disjointly indexed by the original labels L, even with repetitions. No
reducedness of the test algebra A is assumed. -/

open scoped BigOperators
namespace CyclicLocalizationFragment.LogChart
noncomputable section

/-- Labelled rows with a weight on each row. -/
structure Frame (R I L : Type*) where
  /-- Coefficients of each linear form in the weighted frame. -/
  row : L → I → R
  /-- Weight assigned to each form of the frame. -/
  wt : L → R

/-- Assignments of algebra elements to coordinates and inverse variables. -/
abbrev Slots (I L A : Type*) := I ⊕ L → A

variable {I L R A : Type*} [Fintype I] [Fintype L] [CommRing R]
  [CommRing A] [Algebra R A]

/-- Coordinate at the specified input index. -/
@[expose] def X (u : Slots I L A) (i : I) := u (.inl i)
/-- Reciprocal variable at the specified row label. -/
@[expose] def Y (u : Slots I L A) (l : L) := u (.inr l)

variable (F : Frame R I L)

/-- The sum of all labelled weights is zero. -/
@[expose] def balanced : Prop := (∑ l, F.wt l) = 0

/-- Value of a labelled row after extending scalars. -/
@[expose] def form (z : I → A) (l : L) := ∑ i, algebraMap R A (F.row l i) * z i

/-- Logarithmic directional sum using the proposed reciprocal variables. -/
@[expose] def direction (u : Slots I L A) (z : I → A) :=
  ∑ l, algebraMap R A (F.wt l) * Y u l * form F z l

/-- Coefficient of the logarithmic form at the selected coordinate. -/
@[expose] def coeff (u : Slots I L A) (i : I) :=
  ∑ l, algebraMap R A (F.wt l) * Y u l * algebraMap R A (F.row l i)

/-- The marked form equals one and every labelled form has the specified inverse. -/
@[expose] def onOpen (p : L) (u : Slots I L A) : Prop :=
  form F (X u) p = 1 ∧ ∀ l, form F (X u) l * Y u l = 1

/-- Normalized inverse equations and vanishing of all logarithmic coefficients. -/
@[expose] def solves (p : L) (u : Slots I L A) : Prop :=
  onOpen F p u ∧ ∀ i, coeff F u i = 0

theorem direction_eq (u : Slots I L A) (z : I → A) :
    direction F u z = ∑ i, coeff F u i * z i := by
  simp only [direction,form,coeff,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem euler {p : L} {u : Slots I L A} (b : balanced F) (h : onOpen F p u) :
    (∑ i, coeff F u i * X u i) = 0 := by
  rw [← direction_eq]
  calc
    _ = ∑ l, algebraMap R A (F.wt l) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [mul_assoc,mul_comm (Y u l),h.2 l,mul_one]
    _ = 0 := by rw [← map_sum,show (∑ l, F.wt l) = 0 from b,map_zero]

end
end CyclicLocalizationFragment.LogChart
