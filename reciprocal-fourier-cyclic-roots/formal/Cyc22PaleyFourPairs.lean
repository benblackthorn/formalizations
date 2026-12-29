module

public import Cyc22PaleyFourRadius
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem four_flip (i j : F) : ({i,j} : Keys) = {j,i} := by
  apply Finset.ext
  intro x
  simp [or_comm]

theorem four_pair_of {z h k : F} (hne : h ≠ k) (hs : z+z = h+k) :
    ∃ i, fourWings z i = {h,k} := by
  have hn : h-z ≠ 0 := by
    intro e
    apply hne
    linear_combination 2*e + hs
  have he : z+(h-z) = h := by ring
  have hf : z-(h-z) = k := by linear_combination hs
  obtain ⟨i,h₁|h₂⟩ := four_ray_cover _ hn
  · exact ⟨i,by rw [fourWings,h₁,he,hf]⟩
  · exact ⟨i,by rw [fourWings,h₂,← sub_eq_add_neg,sub_neg_eq_add,he,hf,four_flip]⟩

theorem four_pair_disjoint (z : F) {i j : Fin 5} (hn : i ≠ j) :
    Disjoint (fourWings z i) (fourWings z j) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  simp only [fourWings,Finset.mem_insert,Finset.mem_singleton,sub_eq_add_neg] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with e|e
  · exact hn (four_ray_inj i j (add_left_cancel e))
  · exact four_ray_avoid i j (add_left_cancel e)
  · exact four_ray_avoid j i (add_left_cancel e.symm)
  · apply hn
    apply four_ray_inj
    simpa only [neg_neg] using congrArg Neg.neg (add_left_cancel e)

theorem four_pair_sum (z : F) (i : Fin 5) : (∑ x ∈ fourWings z i, x) = 2*z := by
  have hn : z+fourRay i ∉ ({z-fourRay i} : Keys) :=
    fun h => four_separate z i (Finset.mem_singleton.mp h)
  rw [fourWings,Finset.sum_insert hn,Finset.sum_singleton]
  ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
