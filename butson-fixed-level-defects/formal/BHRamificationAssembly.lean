module

public import BHRamificationStatement

import BHRamificationFrame

public section

noncomputable section

namespace BHRamification

open BHWholeGerm (Solution Seed)
open BHPrintedPair.P8 (base)

private theorem cross {H : Seed} (h : Solution H) :
    block H true false * (block H false false).conjTranspose +
      block H true true * (block H false true).conjTranspose = 0 := by
  ext i j
  have ne : ∀ i j, pos true i ≠ pos false j := by decide
  have off := h.1.2.2 (pos true i) (pos false j) (ne i j)
  rw [Fin.sum_univ_six] at off
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_three, add_assoc]
  simp only [add_assoc] at off
  exact off

private theorem forced {E B C D : Block} (h : C * E.conjTranspose + D * B.conjTranspose = 0)
    (d : B.det ≠ 0) : D = -(C * E.conjTranspose * (B⁻¹).conjTranspose) := by
  have cancel : B.conjTranspose * (B⁻¹).conjTranspose = 1 := by
    rw [← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr d),
      Matrix.conjTranspose_one]
  rw [← neg_mul, ← eq_neg_of_add_eq_zero_right h, Matrix.mul_assoc, cancel, Matrix.mul_one]

private theorem fourth (h : seedTests) :
    block (frame base) true true =
      -((side (tr z0) p0).transpose * (corner z0).conjTranspose *
        ((side z0 x0)⁻¹).conjTranspose) := by
  have eq := cross seed_solution
  rw [h.1, h.2.1, h.2.2.1] at eq
  exact forced eq h.2.2.2.2.1.2.2.2.2.2.2

/-- Reconstruct the seed's fourth block from orthogonality and invertibility. -/
theorem assemble_seed (h : seedTests) : assemble z0 x0 p0 = frame base := by
  have all (a b : Bool) : block (assemble z0 x0 p0) a b = block (frame base) a b := by
    cases a <;> cases b
    · rw [h.1]
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · rw [h.2.1]
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · rw [h.2.2.1]
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · rw [fourth h]
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
  have cover : ∀ i : Fin 6, ∃ a j, pos a j = i := by decide
  funext i j
  obtain ⟨a,k,rfl⟩ := cover i
  obtain ⟨b,l,rfl⟩ := cover j
  exact congrArg (fun M : Block => M k l) (all a b)

end BHRamification
end
