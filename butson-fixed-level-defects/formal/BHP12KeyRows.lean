module

public import BHP12MaximumStatement
public import BHC5OrdinaryTrace
public import BHLinearDephase
public import BHP3OrderedCells

public section

/- Change only column labels: (k,x) in the supplied law, (x,k) in
   MaximumStatement.  This is neither transpose nor coefficient twist. -/
noncomputable section

namespace BHP12Maximum.KeyFirst
open Butson.SheetMeasure.Moments (tensor)
open Butson.LinearDephase (anchored)
open BHP3Rect.Numbered (rows)
open scoped ComplexConjugate

/-- Complex matrix indexed by the 25 ordered pairs of quintic residues. -/
abbrev Board := BHPrintedPair.P12.Array25

/-- The seed entries realize the indicated family with the block index first in each column. -/
@[expose] def Agrees (A : Board) (f : F → F → F) : Prop :=
  ∀ s a k x : F, A (s,a) (k,x) = root ^ (a*k + f k s*x).val

/-- Swap the two coordinates in every letter of a tensor word. -/
@[expose] def flipWord (r : ℕ) : Equiv.Perm (Word r) where
  toFun j t := ((j t).2,(j t).1)
  invFun j t := ((j t).2,(j t).1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem twice {r : ℕ} (j : Word r) : flipWord r (flipWord r j) = j := rfl
theorem at_origin (r : ℕ) : flipWord r (zeroWord r) = zeroWord r := rfl

variable {A : Board} {f : F → F → F} {r : ℕ}

theorem entry (h : Agrees A f) (i j : Word r) :
    tensor r A i j = tower f r i (flipWord r j) := by
  change (∏ t : Fin r, A (i t) (j t)) =
    ∏ t : Fin r, root ^ ((i t).2 * (j t).1 + (j t).2 * f (j t).1 (i t).1).val
  apply Finset.prod_congr rfl
  intro t _
  have e := h (i t).1 (i t).2 (j t).1 (j t).2
  rw [mul_comm (f (j t).1 (i t).1)] at e
  exact e

variable {K : Type} [Field K]

/-- Matrix of coefficient values on row and column words of the same length. -/
abbrev Grid (r : ℕ) (K : Type) := Matrix (Word r) (Word r) K

/-- Convert a tensor array between column conventions by swapping each column letter. -/
@[expose] def view (X : Grid r K) : Grid r K := Matrix.of fun i j => X i (flipWord r j)

omit [Field K] in
theorem again (X : Grid r K) : view (view X) = X := rfl

theorem ordered_sum (h : Agrees A f) (σ : K →+* ℂ) (X : Grid r K) (i k : Word r) :
    (∑ j, tensor r A i j * conj (tensor r A k j) *
      (σ (view X i j) - σ (view X k j))) =
    ∑ j, tower f r i j * conj (tower f r k j) * (σ (X i j) - σ (X k j)) := by
  simp only [entry h, view, Matrix.of_apply]
  exact Equiv.sum_comp (flipWord r) (fun j => tower f r i j * conj (tower f r k j) *
    (σ (X i j) - σ (X k j)))

theorem row_iff (h : Agrees A f) (σ : K →+* ℂ) (X : Grid r K) :
    view X ∈ rows σ (tensor r A) ↔ X ∈ rows σ (tower f r) := by
  constructor
  · intro e i k ne
    exact (ordered_sum h σ X i k).symm.trans (e i k ne)
  · intro e i k ne
    exact (ordered_sum h σ X i k).trans (e i k ne)

theorem first_iff (X : Grid r K) :
    view X ∈ anchored K (zeroWord r) ↔ X ∈ anchored K (zeroWord r) := by
  change ((∀ i, X i (flipWord r (zeroWord r)) = 0) ∧
    ∀ j, X (zeroWord r) (flipWord r j) = 0) ↔
    (∀ i, X i (zeroWord r) = 0) ∧ ∀ j, X (zeroWord r) j = 0
  rw [at_origin]
  constructor
  · rintro ⟨l,t⟩
    refine ⟨l,?_⟩
    intro j
    have e := t (flipWord r j)
    rw [twice] at e
    exact e
  · rintro ⟨l,t⟩
    exact ⟨l,fun j => t (flipWord r j)⟩

end BHP12Maximum.KeyFirst
