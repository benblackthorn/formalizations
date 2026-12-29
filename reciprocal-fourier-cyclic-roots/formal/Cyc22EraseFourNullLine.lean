module

public import Cyc22EraseFourRelations
public import Cyc22SquareLast

public section

open Cyc22.LengthInterface renaming coeff → raw

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
open scoped BigOperators Classical
open Cyc22.Rect.Grading.Regular

variable {q : ℂ} {A V : Finset G} {f : G → ℂ}

theorem left_sum_read (q : ℂ) (f : G → ℂ) (i : G) :
    atRow q f i = ∑ j : G, f j * q ^ (j.val * i.val) := by
  unfold atRow
  apply Finset.sum_congr rfl
  intro j _
  rw [raw_comm]; rfl

theorem swapped (h : fullSupport q (A,V)) : fullSupport q (V,A) := by
  obtain ⟨u, v, hu, hv, tu, tv⟩ := h
  refine ⟨v, u, hv, hu, ?_, ?_⟩
  · intro i
    rw [← left_sum_read]
    exact tv i
  · intro j
    change atRow q u j ≠ 0 ↔ j ∉ V
    rw [left_sum_read]
    exact tu j

theorem scale_row {g : G → ℂ} {c : ℂ}
    (h : ∀ i, g i = c * f i) (q : ℂ) (i : G) :
    atRow q g i = c * atRow q f i := by
  unfold atRow
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [h, mul_assoc]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
end
