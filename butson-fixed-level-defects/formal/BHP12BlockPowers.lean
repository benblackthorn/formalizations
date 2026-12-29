module

public import BHP12BlockStatement
public import BHP12TransposeRanks
public import BHP12KeyCanonical
public import BHC5OrdinaryTrace
import BHT11ShiftGram
import Mathlib.Data.Matrix.Diagonal

public section

attribute [local instance] Butson.ShiftChart.Swap.Graph.All.fivePrime

noncomputable section
namespace BHP12Block
open BHP12Maximum BHP12Maximum.KeyFirst
open Butson.SheetMeasure
open Butson.SheetMeasure.Moments (tensor)
open Butson.ShiftChart.BaseComparison (exceptional)
open Butson.DirectionLaw (positive_primitive)
open scoped ComplexConjugate

theorem block_entry (π : Tuple) (s a t j : F) :
    board π (s,a) (t,j) = root ^ (s*t + a*π s j).val := rfl

theorem relation (π : Tuple) (i j : Axis) :
    board π i j = indexed π (j.2,j.1) i := by
  rcases i with ⟨s,a⟩
  rcases j with ⟨t,j⟩
  rw [block_entry, indexed_agrees π j t s a]
  simp only [column, mul_comm t s, mul_comm (π s j) a]

theorem marked_entry (s a t j : F) :
    J (s,a) (t,j) = root ^ (s*t + a*(show F from swapAtOne s j)).val := rfl

theorem marked_eq : J = board exceptional := by
  apply Matrix.ext
  rintro ⟨s,a⟩ ⟨t,j⟩
  rw [marked_entry, relation]
  change _ = indexed exceptional (j,t) (s,a)
  rw [indexed_marked j t s a]
  simp only [distinguished, mul_comm t s, mul_comm (show F from swapAtOne s j) a]

theorem word_relation (π : Tuple) (r : ℕ) :
    tensor r (board π) = turn (flipWord r) (Equiv.refl _) (tensor r (indexed π)) := by
  apply Matrix.ext
  intro i j
  change (∏ t : Fin r, board π (i t) (j t)) =
    ∏ t : Fin r, indexed π ((j t).2,(j t).1) (i t)
  exact Finset.prod_congr rfl fun t _ => relation π (i t) (j t)

private theorem scaled (A : Board) (h : Physical.Gram (fun i j => A j i)) :
    back ((Fintype.card Axis : ℂ)⁻¹) A * A = 1 := by
  have ne : (Fintype.card Axis : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply Matrix.ext
  intro i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  calc
    _ = (Fintype.card Axis : ℂ)⁻¹ * ∑ j, A j k * conj (A j i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [back, Matrix.of_apply]
      ring
    _ = _ := by
      rw [h k i]
      by_cases e : i = k
      · rw [ite_eq_left e.symm, ite_eq_left e, inv_mul_cancel₀ ne]
      · rw [ite_eq_right (Ne.symm e), ite_eq_right e, mul_zero]

private theorem column_gram (π : Tuple) :
    Physical.Gram (fun i j => board π j i) := by
  have hr : Physical.Gram (fun i j => indexed π i j) :=
    Butson.ShiftChart.rows (positive_primitive 5) π (fun _ _ => 0)
  intro i k
  change (∑ j, board π j i * conj (board π j k)) =
    if i = k then (Fintype.card Axis : ℂ) else 0
  simp only [relation]
  rw [hr (i.2,i.1) (k.2,k.1)]
  have e : (i.2,i.1) = (k.2,k.1) ↔ i = k :=
    ⟨fun t => Prod.ext (congrArg Prod.snd t) (congrArg Prod.fst t), by rintro rfl; rfl⟩
  simp only [e]

theorem back_tensor (A : Board) (z : ℂ) (r : ℕ) :
    back (z^r) (tensor r A) = tensor r (back z A) := by
  apply Matrix.ext
  intro i j
  change z^r * conj (∏ t : Fin r, A (j t) (i t)) =
    ∏ t : Fin r, z * conj (A (j t) (i t))
  rw [map_prod, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem inverses (π : Tuple) (r : ℕ) (A : Board)
    (h : A = indexed π ∨ A = board π) :
    back (((Fintype.card Axis : ℂ)⁻¹)^r) (tensor r A) * tensor r A = 1 := by
  have c : Physical.Gram (fun i j => A j i) := by
    rcases h with rfl | rfl
    · exact Butson.ShiftChart.cols (positive_primitive 5) π (fun _ _ => 0)
    · exact column_gram π
  rw [back_tensor, ← map_mul, scaled A c, map_one]

end BHP12Block
