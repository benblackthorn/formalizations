module

public import ButsonQuinticPrinted
import BHPrintedPairQuinticShare

public section

namespace BHPrintedPair.Transfer.Quintic.Solution

open Butson.Quintic
open Filter
open scoped Topology

theorem answer : Butson.Quintic.quinticProposition :=
  BHPrintedPair.Transfer.Quintic.quintic_positive_share.1

/-- The two displayed columns differ in their outer key. Only the row
    chooses the exceptional permutation. No stationary-origin assumption. -/
theorem on_J :
    J 1 0 = 1 ∧ J 1 1 = 0 ∧
    (∀ x : F, x ≠ 0 → x ≠ 1 → J 1 x = x) ∧
    (∀ s x : F, s ≠ 1 → J s x = x) ∧
    matrix J (1,2) (1,0) = ZMod.stdAddChar (3 : F) ∧
    matrix J (1,2) (0,0) = ZMod.stdAddChar (2 : F) ∧
    Tendsto (fun r => S J r / R J r) atTop (𝓝 (1 / 663552)) ∧
    (∀ᶠ r in atTop, 0 < R' J r (fun t => ((r : F), (t.val : F)))) ∧
    Tendsto (fun r => S' J r (fun t => ((r : F), (t.val : F))) /
      R' J r (fun t => ((r : F), (t.val : F)))) atTop (𝓝 (1 / 663552)) ∧
    Tendsto (printedGap J) atTop (𝓝 (663551 / 6635520)) ∧
    ∀ P : Profile, ∃ a : ℝ, Tendsto (printedGap P) atTop (𝓝 a) ∧ a ≤ 663551 / 6635520 := by
  have h := quintic_positive_share.1.2.2.2.1 (fun r t => ((r : F), (t.val : F)))
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, quintic_positive_share.1.2.2.1,
    h.1, h.2, quintic_positive_share.2, ?_⟩
  · change ZMod.stdAddChar ((1 : F) * 1 + 2 * J 1 0) = _
    rw [show (1 : F) * 1 + 2 * J 1 0 = 3 by decide]
  · change ZMod.stdAddChar ((1 : F) * 0 + 2 * J 1 0) = _
    rw [show (1 : F) * 0 + 2 * J 1 0 = 2 by decide]
  · intro P
    obtain ⟨a, b, p, j, le⟩ := quintic_positive_share.1.2.2.2.2 P
    rw [tendsto_nhds_unique j quintic_positive_share.2] at le
    exact ⟨a, p, le⟩

/-- Concrete original-board witness; the separate all-profile bound remains `on_J`. -/
theorem on_J_instance :
    J 1 0 = 1 ∧ J 1 1 = 0 ∧
    (∀ x : F, x ≠ 0 → x ≠ 1 → J 1 x = x) ∧
    (∀ s x : F, s ≠ 1 → J s x = x) ∧
    matrix J (1,2) (1,0) = ZMod.stdAddChar (3 : F) ∧
    matrix J (1,2) (0,0) = ZMod.stdAddChar (2 : F) ∧
    Tendsto (fun r => S J r / R J r) atTop (𝓝 (1 / 663552)) ∧
    (∀ᶠ r in atTop, 0 < R' J r (fun t => ((r : F), (t.val : F)))) ∧
    Tendsto (fun r => S' J r (fun t => ((r : F), (t.val : F))) /
      R' J r (fun t => ((r : F), (t.val : F)))) atTop (𝓝 (1 / 663552)) ∧
    Tendsto (printedGap J) atTop (𝓝 (663551 / 6635520)) := by
  obtain ⟨a, b, c, d, e, f, _, h, i, _, _⟩ := on_J
  exact ⟨a, b, c, d, e, f, answer.2.2.1, h, i, quintic_positive_share.2⟩

end BHPrintedPair.Transfer.Quintic.Solution
