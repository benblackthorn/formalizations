module

public import ConductorDescent.Applications.LeastPrimitive
import ConductorDescent.Applications.MotionReadFrame
public import ConductorDescent.Applications.DigitSystems
import ConductorDescent.Applications.OddPairs
import ConductorDescent.Applications.MotionPermute

/-!
# Choosing the odd masks without changing either minimum

A change of the time coordinate preserves the number of moving
sites. Negating the heights on a reversed row also preserves that
number and their absolute bound.
-/

public section

namespace ConductorDescent.MinimalMotion

open Motion

open OddCatalog
open DigitCheck

variable {A B : CyclicTime 29 → ℂ} {U V : Heights} {r n : ℕ}

private theorem count (U : Heights) (e : Equiv.Perm (CyclicTime 29)) :
    (support (U ∘ e)).card = (support U).card := by
  simp only [support, Finset.card_filter, Function.comp_apply]
  exact Equiv.sum_comp e (fun i => if U i ≠ 0 then (1 : ℕ) else 0)

private theorem reversed (V : Heights) : (support (reverse V)).card = (support V).card := by
  rw [← count V (Equiv.inv _), support, support]
  simp only [reverse, neg_ne_zero, Function.comp_apply, Equiv.inv_apply]

private theorem move (h : Least U V r) (hf : Frame A B U V 5)
    (hr : Relates (oddSites U) (oddSites V) (leftMask n) (rightMask n)) :
    ∃ C D X Y, Frame C D X Y 5 ∧ Least X Y r ∧
      oddSites X = leftMask n ∧ oddSites Y = rightMask n := by
  obtain ⟨a, b, c, e, ha, hc, hs, ht⟩ := hr
  rcases hc with rfl | rfl
  · refine ⟨_, _, _, _, hf.read ha b e, h.transfer ?_ ?_, axis_mask ha hs, axis_mask ha ht⟩
    · rw [mass, count, count, mass]
    exact ⟨fun _ => h.limited.1 _, fun _ => h.limited.2 _⟩
  have he := reverse_mask ht
  rw [recode_odd (g := id) (fun _ => rfl)] at he
  refine ⟨_, _, _, _, hf.reflected.read ha b e, h.transfer ?_ ?_, axis_mask ha hs,
    axis_mask ha he⟩
  · rw [mass, count, count, reversed, mass]
  refine ⟨fun _ => h.limited.1 _, fun i => ?_⟩
  rw [Function.comp_apply, reverse, abs_neg]
  exact h.limited.2 _

theorem Least.locate (h : Least U V r) (hf : Frame A B U V 5) :
    ∃ n < 327, ∃ C D X Y, Frame C D X Y 5 ∧ Least X Y r ∧
      oddSites X = leftMask n ∧ oddSites Y = rightMask n := by
  have ho := (hf.counts 4).odd_pair (h.primitive hf).odd
  obtain ⟨z, hz, he⟩ := covers ho
  obtain ⟨n, hn, rfl⟩ := reaches hz
  rw [← (physical hn).1, ← (physical hn).2] at he
  refine ⟨n, hn, ?_⟩
  rcases he with ht | ht
  · exact move h hf ht
  exact move h.swap hf.swap ht

end ConductorDescent.MinimalMotion
