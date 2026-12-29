module

public import Cyc22EraseLiveNormalized
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
open scoped BigOperators Classical
open Cyc22.LengthInterface.Boundary

variable {q : ℂ} {X Y Z : Finset G}

theorem crossing (q : ℂ) (h w : G → ℂ) :
    (∑ i, h i * wave q w i) = ∑ j, wave q h j * w j := by
  simp only [wave, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  refine Finset.sum_congr rfl ?_
  intro i _
  have symm : coeff q i j = coeff q j i := by rw [coeff, coeff, Nat.mul_comm]
  rw [symm, mul_left_comm, mul_assoc]

theorem no_single (first : Live q X Y) (second : Live q Z Y) (i : G)
    (only : ∀ k, k ∈ X ∧ k ∉ Z ↔ k = i) : False := by
  obtain ⟨h,_,l⟩ := first.2.2.2
  obtain ⟨_,w,r⟩ := second.2.2.2
  have vanish : (∑ j, wave q h j * w j) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases sel : j ∈ Y
    · have zero : wave q h j = 0 := by
        by_contra nz
        exact (Finset.mem_compl.mp ((l.2.2.1 j).mp nz)) sel
      rw [zero, zero_mul]
    · have zero : w j = 0 := by
        by_contra nz
        exact sel ((r.2.1 j).mp nz)
      rw [zero, mul_zero]
  rw [← crossing, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at vanish
  · obtain ⟨inside,outside⟩ := (only i).mpr rfl
    exact mul_ne_zero ((l.1 i).mpr inside)
      ((r.2.2.2 i).mpr (Finset.mem_compl.mpr outside)) vanish
  · intro k _ ne
    by_contra nz
    have hn : h k ≠ 0 := fun z => nz (by rw [z,zero_mul])
    have wn : wave q w k ≠ 0 := fun z => nz (by rw [z,mul_zero])
    exact ne ((only k).mp ⟨(l.1 k).mp hn, Finset.mem_compl.mp ((r.2.2.2 k).mp wn)⟩)

theorem same_column (hq : IsPrimitiveRoot q 22) (src : Live q X Y) (a : Gate.Step) :
    Live q (LiveTwo.pullMask a X) Y := by
  let b : Gate.Step := (1,0)
  obtain ⟨hr, prior⟩ := LiveTwo.preimage hq src a b
  have eqn : LiveTwo.pullMask b Y = Y := by
    ext j
    have e : Gate.act b j = j := by
      change (1 : G)*j+0 = j
      rw [one_mul, add_zero]
    rw [LiveTwo.at_pull, e]
  rw [eqn] at prior
  exact (Gate.Root.same_live hr hq prior.1 prior.2.1).mp prior

theorem affine_veto (hq : IsPrimitiveRoot q 22) (src : Live q X Y)
    (a : Gate.Step) (i : G) (only : ∀ k, k ∈ X ∧ Gate.act a k ∉ X ↔ k = i) :
    False := by
  apply no_single src (same_column hq src a) i
  intro k
  rw [LiveTwo.at_pull]
  exact only k

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
end
