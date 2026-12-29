module

public import BHKarlssonSeed

import BHKarlssonRead

public section

noncomputable section

namespace BHKarlsson

open BHPrintedPair.P8 (base)
open scoped ComplexConjugate

private theorem middle {r : ℝ} (h : r^2 = 2) (i j : Fin 2) :
    blocks (initial r) 1 1 i j = oct r (label 1 1 i j) := by
  have e : ∀ i j, label 1 1 i j = ![![2,1],![4,7]] i j := by decide +kernel
  rw [e]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [blocks, initial, cell, side, top, core, entry, oct, anchor,
      Complex.mul_re, Complex.mul_im] <;> nlinarith [h]

private theorem right {r : ℝ} (h : r^2 = 2) (i j : Fin 2) :
    blocks (initial r) 1 2 i j = oct r (label 1 2 i j) := by
  have e : ∀ i j, label 1 2 i j = ![![6,4],![3,5]] i j := by decide +kernel
  rw [e]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [blocks, initial, cell, side, top, core, entry, oct, anchor,
      Complex.mul_re, Complex.mul_im] <;> nlinarith [h]

private theorem bottom {r : ℝ} (h : r^2 = 2) (i j : Fin 2) :
    blocks (initial r) 2 1 i j = oct r (label 2 1 i j) := by
  have e : ∀ i j, label 2 1 i j = ![![4,5],![6,3]] i j := by decide +kernel
  rw [e]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [blocks, initial, cell, side, top, core, entry, oct, anchor,
      Complex.mul_re, Complex.mul_im] <;> nlinarith [h]

private theorem corner {r : ℝ} (h : r^2 = 2) (i j : Fin 2) :
    blocks (initial r) 2 2 i j = oct r (label 2 2 i j) := by
  have e : ∀ i j, label 2 2 i j = ![![7,1],![4,2]] i j := by decide +kernel
  rw [e]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [blocks, initial, cell, side, top, core, entry, oct, anchor,
      Complex.mul_re, Complex.mul_im] <;> nlinarith [h]

private theorem initial_entry {r : ℝ} (h : r^2 = 2) (u v : Fin 3) (i j : Fin 2) :
    blocks (initial r) u v i j = oct r (label u v i j) := by
  fin_cases u <;> fin_cases v
  · fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> fin_cases j <;> rfl
  · exact middle h i j
  · exact right h i j
  · fin_cases i <;> fin_cases j <;> rfl
  · exact bottom h i j
  · exact corner h i j

theorem at_origin (c : Bool) : assemble c (initial (pole c)) = base := by
  funext i j
  obtain ⟨⟨u,k⟩,rfl⟩ := (rowIndex c).surjective i
  obtain ⟨⟨v,l⟩,rfl⟩ := (colIndex c).surjective j
  rw [assemble_entry]
  exact (initial_entry (pole_sq c) u v k l).trans (tile_base c u v k l).symm

theorem recovered (c : Bool) :
    coreA c base = core (entry (pole c) 1) (entry (-(pole c)) 1) := by
  rw [← at_origin c, coreA_assemble]
  · rfl
  · exact (by simp [Phase] : Phase 1)
  · exact anchor_phase (pole_sq c)

theorem values_proof : values := by
  intro c
  simp only [coreB, recovered]
  change (‖entry (pole c) 1‖ ^ 2, ‖-1-entry (pole c) 1‖ ^ 2) = _
  rw [entry_norm (pole_sq c), comp_norm (pole_sq c)]
  cases c <;> simp [pole, sub_eq_add_neg, neg_div]

end BHKarlsson
end
