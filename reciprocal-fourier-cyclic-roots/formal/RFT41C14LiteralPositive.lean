module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import RFT51C14ProductPresentation
public import Mathlib.Basic.Complex.Basic
import RFT41C14BoundaryProductPrice

public section

/- The literal positive-length cyclic sums have an ordinary natural index.
   Their generated ideal agrees with the Option (Fin 13) presentation. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test.Marks
open CyclicLocalizationFragment.LogChart
open scoped BigOperators Classical

/-- Product relation and cyclic sums of lengths one through thirteen. -/
@[expose] def cyclicRows14 : Set (MvPolynomial (ZMod 14) ℂ) :=
  {f | f = (∏ i : ZMod 14, MvPolynomial.X i) - 1 ∨
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 13 ∧
      f = ∑ i : ZMod 14, ∏ a ∈ Finset.range k, MvPolynomial.X (i + (a : ZMod 14))}

theorem cyclicRows14_range :
    cyclicRows14 = Set.range (ProductFourteen.relation
      (fun i : ZMod 14 => (MvPolynomial.X i : MvPolynomial (ZMod 14) ℂ))) := by
  apply Set.ext
  intro f
  constructor
  · intro hf
    rcases hf with e | ⟨k, lo, hi, e⟩
    · exact ⟨none, e.symm⟩
    · cases k with
      | zero => exact (Nat.not_succ_le_zero 0 lo).elim
      | succ j => exact ⟨some ⟨j, hi⟩, e.symm⟩
  · rintro ⟨row, rfl⟩
    cases row with
    | none => exact Or.inl rfl
    | some j =>
      have hj := j.isLt
      exact Or.inr ⟨j.val + 1, Nat.succ_pos j.val, hj, rfl⟩

theorem cyclicRows14_ideal :
    Ideal.span cyclicRows14 = ProductFourteen.displayed := by
  exact congrArg (fun S : Set (MvPolynomial (ZMod 14) ℂ) => Ideal.span S)
    cyclicRows14_range

theorem cyclicRows14_length {q : ℂ} (hq : IsPrimitiveRoot q 14) :
    Module.Finite ℂ (MvPolynomial (ZMod 14) ℂ ⧸ Ideal.span cyclicRows14) ∧
    Module.finrank ℂ (MvPolynomial (ZMod 14) ℂ ⧸ Ideal.span cyclicRows14) = 8464344 := by
  exact Eq.mpr (congrArg (fun J : Ideal (MvPolynomial (ZMod 14) ℂ) =>
    Module.Finite ℂ (MvPolynomial (ZMod 14) ℂ ⧸ J) ∧
    Module.finrank ℂ (MvPolynomial (ZMod 14) ℂ ⧸ J) = 8464344)
    cyclicRows14_ideal) (product_length hq)

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test.Marks
