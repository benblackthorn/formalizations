module

public import ConductorDescent.Statements.SmithSteps
public import ConductorDescent.Statements.SquareMinors
import ConductorDescent.Support.SmithBounds
import ConductorDescent.Further.Sharp
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Two comparison lattices

Two reversed edges give a diagonal of twos. Adding a slot to each
side allows an odd minor of order four attaining the bound five.
-/

public section

namespace ConductorDescent.Examples

open Comparison

private def twice : Comparisons 2 2 := fun i =>
  let b := decide (i.val = 1)
  ((b, 1, 0), (b, 0, 1))

private theorem two_diagonal : ComparisonDiagonal twice (fun _ => 2) := by
  refine ⟨fun _ _ _ => dvd_refl _, LinearEquiv.refl _ _, fun y => ?_⟩
  change InComparisonImage twice y ↔ ∀ i, (2 : ℤ) ∣ y i
  constructor
  · rintro ⟨x, _, eq⟩ i
    refine ⟨incidenceValue x (twice i).1, ?_⟩
    rw [← eq]
    simp only [twice, incidenceValue]
    omega
  intro even
  choose a ha using even
  refine ⟨fun b j => if j = 0 then 0 else a (if b then 1 else 0),
    fun _ => rfl, fun i => ?_⟩
  rw [ha]
  fin_cases i <;> simp [twice, incidenceValue] <;> omega

theorem diagonal_twos :
    ∃ M : Comparisons 2 2, ComparisonDiagonal M (fun _ => 2) ∧ IsSmithExponent M 2 := by
  refine ⟨twice, two_diagonal, (smith_equation _ _ _ _ two_diagonal 2).mp ?_⟩
  exact Or.inr ⟨1, by decide, rfl, by decide⟩

theorem separate_twos :
    ∃ (M : Comparisons 2 2) (e : Bool → ℕ), ¬ HasCross M ∧
      (∀ b, IsSmithExponent (localComparisons M b) (e b)) ∧
      Nat.lcm (e false) (e true) = 2 := by
  have no : ¬ HasCross twice := fun ⟨_, h⟩ => h.1 rfl
  obtain ⟨e, each, both, _⟩ := local_exponents 2 2 twice (by decide) no
  have two := (smith_equation _ _ _ _ two_diagonal 2).mp (Or.inr ⟨1, by decide, rfl, by decide⟩)
  exact ⟨twice, e, no, fun b => (each b).1,
    Nat.le_antisymm (both.2.2 _ two.1 two.2.1) (two.2.2 _ both.1 both.2.1)⟩

open Further.Doubling in
theorem odd_exponent_five :
    ∃ (n : ℕ) (M : Comparisons 3 n), HasCross M ∧
      IsSmithExponent M 5 ∧ 5 ≤ comparisonBound 3 := by
  let e := (Fintype.equivFin (Index 1)).symm
  have mixed := cross e false (by decide)
  have smith : IsSmithExponent (matrix false e) 5 := exponent e false
  exact ⟨_, _, mixed, smith,
    cross_exponent 3 _ (matrix false e) mixed 5 smith 5 ⟨2, rfl⟩ (dvd_refl 5)⟩

private def fourEdges : Comparisons 3 4 :=
  ![((false, 2, 1), (false, 1, 0)), ((true, 2, 1), (true, 1, 0)),
    ((false, 2, 0), (true, 1, 2)), ((true, 2, 0), (false, 1, 0))]

private def fourColumns : Fin 4 ↪ Bool × Fin 3 where
  toFun := ![(false, 1), (false, 2), (true, 1), (true, 2)]
  inj' := by intro i j; fin_cases i <;> fin_cases j <;> decide

private theorem five : (minor fourEdges fourColumns).natAbs = 5 := by
  unfold minor
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three]
  decide +kernel

private theorem mixed : HasCross fourEdges := ⟨2, by decide⟩

private theorem unmarked : ∀ i, (fourColumns i).2 ≠ 0 := by decide

theorem laplace_at_five :
    ∃ (M : Comparisons 3 4) (J : Fin 4 ↪ Bool × Fin 3),
      HasCross M ∧ (∀ i, (J i).2 ≠ 0) ∧ (minor M J).natAbs = 5 ∧
      1 ≤ crossRows M ∧ (minor M J).natAbs ≤ 2 ^ (4 - 1 : ℕ) := by
  have h := laplace_bound _ _ _ _ (by decide) (by decide) unmarked mixed
    (fun eq => by have := five; rw [eq] at this; contradiction)
  exact ⟨fourEdges, fourColumns, mixed, unmarked, five, h.1,
    h.2.2.2.2.1.trans h.2.2.2.2.2⟩

theorem odd_minor_five :
    ∃ (M : Comparisons 3 4) (J : Fin 4 ↪ Bool × Fin 3),
      HasCross M ∧ (∀ i, (J i).2 ≠ 0) ∧
      (minor M J).natAbs = comparisonBound 3 ∧ (minor M J).natAbs ≤ comparisonBound 3 := by
  have h := cross_minor_cases _ _ _ _ (by decide) (by decide) unmarked mixed
    (fun eq => by have := five; rw [eq] at this; contradiction)
  exact ⟨fourEdges, fourColumns, mixed, unmarked, five,
    h.2.2 _ (by rw [five]; exact ⟨2, rfl⟩) (dvd_refl _)⟩

end ConductorDescent.Examples
