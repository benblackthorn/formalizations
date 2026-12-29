module

import Mathlib.LinearAlgebra.Dimension.Localization
public import RFT41C14BoundaryRow
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

/- In the kernel of project, every remaining coefficient belongs
   to a selected time coordinate. This includes A=∅ and A=univ. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test.Marks
open RF.T41.Fourteen.PhysicalLength.Chirp
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open scoped Classical

variable (q : ℂ) (J : Finset Mark)

/-- Linear combination of the selected time forms. -/
def put (z : ↥(times J) → ℂ) : Cap.Test Key :=
  ∑ i : ↥(times J), z i • L q (.inl i.val)

theorem put_mem (z : ↥(times J) → ℂ) :
    put q J z ∈ Cap.block (L q) J := by
  apply (Cap.block (L q) J).sum_mem
  intro i _
  apply (Cap.block (L q) J).smul_mem
  exact Submodule.subset_span ⟨.inl i.val,(time_mem J i.val).mp i.property,rfl⟩

theorem put_zero (z : ↥(times J) → ℂ) :
    pick ((times J)ᶜ) (put q J z) = 0 := by
  rw [put,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul,selected_time q J i.val i.property,smul_zero]

theorem put_read (z : ↥(times J) → ℂ) (i : ↥(times J)) :
    pick (times J) (put q J z) i = z i := by
  rw [put,map_sum,Finset.sum_apply]
  have other (j : ↥(times J)) (ne : j ≠ i) :
      pick (times J) (z j • L q (.inl j.val)) i = 0 := by
    have n : j.val ≠ i.val := fun h => ne (Subtype.ext h)
    change z j * Cap.pulse Key i.val j.val = 0
    simp [Cap.pulse,n]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ n => other j n)]
  change z i * Cap.pulse Key i.val i.val = z i
  simp [Cap.pulse]

/-- Selected time combination viewed in the projection kernel. -/
def store (z : ↥(times J) → ℂ) : LinearMap.ker (project q J) :=
  ⟨⟨_,put_mem q J z⟩,LinearMap.mem_ker.mpr (put_zero q J z)⟩

/-- Coordinates of a kernel element at the selected time sites. -/
def readout (f : LinearMap.ker (project q J)) : ↥(times J) → ℂ :=
  pick (times J) f.val.val

theorem put_back (f : LinearMap.ker (project q J)) :
    store q J (readout q J f) = f := by
  apply Subtype.ext
  apply Subtype.ext
  change put q J (readout q J f) = f.val.val
  have each (i : Key) : put q J (readout q J f) (Cap.pulse Key i) =
      f.val.val (Cap.pulse Key i) := by
    by_cases h : i ∈ times J
    · exact put_read q J _ ⟨i,h⟩
    · let t : ↥((times J)ᶜ) := ⟨i,Finset.mem_compl.mpr h⟩
      have a := congrFun (put_zero q J (readout q J f)) t
      have b := congrFun (LinearMap.mem_ker.mp f.property) t
      exact a.trans b.symm
  apply LinearMap.ext
  intro x
  have expand : (∑ i : Key, x i • Cap.pulse Key i) = x := by
    funext i
    rw [Finset.sum_apply]
    simp [Cap.pulse,mul_ite]
  rw [← expand,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,each i]

/-- Identification of the projection kernel with selected time coordinates. -/
def axisEquiv : LinearMap.ker (project q J) ≃ₗ[ℂ] (↥(times J) → ℂ) where
  toFun := readout q J
  invFun := store q J
  left_inv := put_back q J
  right_inv z := funext (put_read q J z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem kernel_count :
    Module.finrank ℂ (LinearMap.ker (project q J)) = (times J).card := by
  rw [(axisEquiv q J).finrank_eq,Module.finrank_pi,Fintype.card_coe]

theorem span_count :
    Module.finrank ℂ (Submodule.span ℂ ((literal14 q) '' (↑J : Set Mark))) =
      (times J).card + (square q (tones J) ((times J)ᶜ)).rank := by
  let E := Cap.coordinates Key
  let : Module.Finite ℂ (Cap.Test Key) :=
    Module.Finite.of_surjective E.symm.toLinearMap E.symm.surjective
  have e := LinearMap.finrank_range_add_finrank_ker (project q J)
  rw [row_count,kernel_count,Nat.add_comm] at e
  exact e.symm

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test.Marks
