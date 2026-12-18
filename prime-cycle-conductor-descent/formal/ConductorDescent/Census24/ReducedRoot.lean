module

public import ConductorDescent.Census24.MotionProposal
import ConductorDescent.Census24.FirstBound

/-!
# Reduction to seventy-four nodes

Apply the motion checks in four consecutive groups of rectangles.
The allowed total over the oriented three-column pairs is 45,056.
Each of the two words underwent one of three initial translations.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical
open Packed renaming Group → Rectangle

private theorem part₁ : reduced reductionData.1
    (retained 3 initialMenu initialMenu (initialReport.2.take 128))
    (sequence (reductionData.2.take 16)) = some 2048 := by decide +kernel

private theorem part₂ : reduced reductionData.1
    (retained 3 initialMenu initialMenu ((initialReport.2.drop 128).take 128))
    (sequence ((reductionData.2.drop 16).take 16)) = some 34816 := by decide +kernel

private theorem part₃ : reduced reductionData.1
    (retained 3 initialMenu initialMenu ((initialReport.2.drop 256).take 128))
    (sequence ((reductionData.2.drop 32).take 16)) = some 8192 := by decide +kernel

private theorem part₄ : reduced reductionData.1
    (retained 3 initialMenu initialMenu (initialReport.2.drop 384))
    (sequence (reductionData.2.drop 48)) = some 0 := by decide +kernel

private theorem combine {g : List Rectangle} {i a b : ℕ}
    (h : total 3 (retained 3 initialMenu initialMenu ((g.drop i).take 128)) ≤ a)
    (k : total 3 (retained 3 initialMenu initialMenu (g.drop (i+128))) ≤ b) :
    total 3 (retained 3 initialMenu initialMenu (g.drop i)) ≤ a+b := by
  have eq : retained 3 initialMenu initialMenu (g.drop i) =
      retained 3 initialMenu initialMenu ((g.drop i).take 128) ++
        retained 3 initialMenu initialMenu (g.drop (i+128)) := by
    simp only [← List.drop_drop, retained, ← List.flatMap_append, List.take_append_drop]
  rw [eq, total_append]
  exact Nat.add_le_add h k

theorem of_estimates (h : Bounds 3 reductionData.1) : solutions.card ≤ 405504 := by
  have h₃ := combine (i := 256) (h.reduced_le part₃) (h.reduced_le part₄)
  have h₂ := combine (i := 128) (h.reduced_le part₂) h₃
  have h₁ := combine (g := initialReport.2) (i := 0) (h.reduced_le part₁) h₂
  rw [List.drop_zero] at h₁
  exact first_bound.trans (Nat.mul_le_mul_left 9 h₁)

end ConductorDescent.Census24
