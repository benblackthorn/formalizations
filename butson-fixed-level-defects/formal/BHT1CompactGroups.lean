module

public import BHT1LiteralGroup
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Bases

import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

/- Coordinatewise topology throughout. No operator-norm choice or
   compactness assumption on an auxiliary representation is used. -/
namespace Butson.TensorScale.Literal

open Butson.SheetMeasure.Physical (Balanced)
open scoped ComplexConjugate

private theorem unit_entry {J : Type} [Fintype J] [DecidableEq J]
    {A : Matrix J J ℂ} (h : A ∈ Matrix.unitaryGroup J ℂ) (i j : J) :
    ‖A i j‖ ≤ 1 := by
  have row := congrArg (fun B : Matrix J J ℂ => B i i) (Matrix.mem_unitaryGroup_iff.mp h)
  change (A * star A) i i = (1 : Matrix J J ℂ) i i at row
  rw [Matrix.star_eq_conjTranspose,Matrix.mul_apply,Matrix.one_apply,ite_eq_left rfl] at row
  have sq : (∑ k, ‖A i k‖^2) = 1 := by
    simpa only [Complex.re_sum,Matrix.conjTranspose_apply,Complex.star_def,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re,Complex.one_re]
      using congrArg Complex.re row
  have le : ‖A i j‖^2 ≤ 1 :=
    (Finset.single_le_sum (f := fun k => ‖A i k‖^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)).trans_eq sq
  nlinarith only [le,sq_nonneg (‖A i j‖ - 1)]

theorem unitary_compact (J : Type) [Fintype J] [DecidableEq J] :
    CompactSpace ↥(Matrix.unitaryGroup J ℂ) := by
  let disk := Metric.closedBall (0 : ℂ) 1
  have cd : IsCompact disk := isCompact_closedBall _ _
  let strip := {v : J → ℂ | ∀ j, v j ∈ disk}
  have cs : IsCompact strip :=
    isCompact_pi_infinite (X := fun _ : J => ℂ) (s := fun _ => disk) fun _ => cd
  let box := {A : Matrix J J ℂ | ∀ i, A i ∈ strip}
  have cb : IsCompact box :=
    isCompact_pi_infinite (X := fun _ : J => J → ℂ) (s := fun _ => strip) fun _ => cs
  have closed : IsClosed (Matrix.unitaryGroup J ℂ : Set (Matrix J J ℂ)) := isClosed_unitary
  refine isCompact_iff_compactSpace.mp (cb.of_isClosed_subset closed ?_)
  intro A h i j
  apply Metric.mem_closedBall.mpr
  rw [dist_zero_right]
  exact unit_entry h i j

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {q : ℕ} [NeZero q] {ξ : ℂ} (H : Matrix I I ℂ)
  (hz : IsPrimitiveRoot ξ q) (ht : ∀ i j, H i j ^ q = 1) (h : Balanced H)

theorem joint_compact : CompactSpace (joint H hz ht h) := by
  let : CompactSpace (Ambient I) := unitary_compact (I × I)
  have c := (Subgroup.closure (Set.range (letter H hz ht h))).isClosed_topologicalClosure
  exact isCompact_iff_compactSpace.mp c.isCompact

theorem cyclic_compact : CompactSpace (cyclic H hz ht h) := by
  let : CompactSpace (joint H hz ht h) := joint_compact H hz ht h
  have c := Subgroup.isClosed_topologicalClosure
    (Subgroup.closure ({liftLetter H hz ht h 1} : Set (joint H hz ht h)))
  rw [cyclic_for_readback H hz ht h]
  exact isCompact_iff_compactSpace.mp c.isCompact

theorem joint_second : SecondCountableTopology (joint H hz ht h) := by
  let : SecondCountableTopology (Matrix (I × I) (I × I) ℂ) :=
    inferInstanceAs (SecondCountableTopology ((I × I) → (I × I) → ℂ))
  let : SecondCountableTopology (Ambient I) :=
    inferInstanceAs (SecondCountableTopology
      ↥(Matrix.unitaryGroup (I × I) ℂ : Set (Matrix (I × I) (I × I) ℂ)))
  exact inferInstanceAs (SecondCountableTopology ↥(joint H hz ht h : Set (Ambient I)))

end Butson.TensorScale.Literal
