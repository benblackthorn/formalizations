module

public import Cyc22RestSizes

/-! Means and third moments distinguish the parameter without a stabilizer lookup. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Seed

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Sum of the cubed displacements from a chosen center. -/
@[expose] def centeredThird (S : Keys) (y : F) : F := ∑ x ∈ S, (x-y)^3

/-- Nonzero cardinality and cubic moment with vanishing first moment in the field. -/
@[expose] def Rigid (S : Keys) : Prop :=
  (S.card : F) ≠ 0 ∧ (∑ x ∈ S, x) = 0 ∧ (∑ x ∈ S, x^3) ≠ 0

theorem more_rigid : Rigid more := by
  have he : more = ({0,1,-1,2,3,6} : Keys) := by
    ext x
    simp only [more, less, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    simp only [or_assoc]
  have h0 : (0 : F) ∉ ({1,-1,2,3,6} : Keys) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; decide
  have h1 : (1 : F) ∉ ({-1,2,3,6} : Keys) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; decide
  have hn : (-1 : F) ∉ ({2,3,6} : Keys) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; decide
  have h2 : (2 : F) ∉ ({3,6} : Keys) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; decide
  have h3 : (3 : F) ∉ ({6} : Keys) := by rw [Finset.mem_singleton]; decide
  refine ⟨by rw [more_size]; decide, ?_, ?_⟩ <;>
    rw [he, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert hn,
      Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton] <;> decide

theorem plus_rigid : Rigid plus := by
  have he : plus = ({1,2,-3,5,-5} : Keys) := by
    ext x
    simp only [plus, pole, doubled, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    simp only [or_assoc]
  have h1 : (1 : F) ∉ ({2,-3,5,-5} : Keys) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; decide
  have h2 : (2 : F) ∉ ({-3,5,-5} : Keys) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; decide
  have hn : (-3 : F) ∉ ({5,-5} : Keys) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; decide
  have h5 : (5 : F) ∉ ({-5} : Keys) := by rw [Finset.mem_singleton]; decide
  refine ⟨by rw [plus_size]; decide, ?_, ?_⟩ <;>
    rw [he, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert hn,
      Finset.sum_insert h5, Finset.sum_singleton] <;> decide

theorem copy_first {S : Keys} (h : Rigid S) (y : F) {m : F} (hm : m ≠ 0) :
    (∑ x ∈ copy y m S, x) = (S.card : F)*y := by
  unfold copy
  rw [Finset.sum_image (affine_inj y hm).injOn, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, h.2.1, mul_zero, add_zero]

theorem copy_third (S : Keys) (y : F) {m : F} (hm : m ≠ 0) :
    centeredThird (copy y m S) y = m^3 * ∑ x ∈ S, x^3 := by
  unfold centeredThird copy
  rw [Finset.sum_image (affine_inj y hm).injOn, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem undo_cube {x : F} (hx : x ≠ 0) : (x^3)^7 = x := by
  calc
    _ = (x^10)^2*x := by ring
    _ = x := by rw [tenth_power hx, one_pow, one_mul]

theorem rigid_copy {S : Keys} (h : Rigid S) {y z m l : F} (hm : m ≠ 0) (hl : l ≠ 0)
    (he : copy y m S = copy z l S) : y = z ∧ m = l := by
  have hu := copy_first h y hm
  rw [he, copy_first h z hl] at hu
  have ey := mul_left_cancel₀ h.1 hu.symm
  subst z
  have ht := copy_third S y hm
  rw [he, copy_third S y hl] at ht
  have ep := mul_right_cancel₀ h.2.2 ht.symm
  exact ⟨rfl, by rw [← undo_cube hm, ep, undo_cube hl]⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Seed
