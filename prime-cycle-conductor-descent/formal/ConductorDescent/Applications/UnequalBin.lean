module

public import ConductorDescent.Applications.UnequalPolar
public import ConductorDescent.Applications.TwinLow
import Mathlib.Tactic.Abel

/-!
# The directed bin as a linear test

Take the bin at one with the second word reflected. The
inner skew cancels the mixed terms at the two middle masks.
The remaining identity is affine in D and W.
-/

public section

namespace ConductorDescent.Unequal

open Triples
open Twin (Aligned Low corr corr_add corr_add_right corr_one corr_sub corr_sub_right)

variable {D A X Z W : Part} {u v : ResidueWord} {s : CyclicTime 29}

private theorem directed (h : Aligned D A X Z W)
    (hb : ∀ t, corr (ink A) (ink D) t + corr (ink X) (ink A) t +
      corr (1 - (ink A + ink X) - ink D) (ink X) t +
      (corr (1 - (ink A + ink Z) - ink W) (ink A) t + corr (ink A) (ink Z) t +
        corr (ink Z) (ink W) t) = 0) :
    Directed D A X Z W := by
  have ha : (A.card : ZMod 5) = 0 := by rw [h.five]; decide
  have hx : (X.card : ZMod 5) = 0 := by
    rcases h.sizes with he | he | he <;> rw [he] <;> decide
  intro t
  have he := h.inner t
  rw [Twin.delta, corr_sub_right, corr_sub] at he
  have hi := hb t
  simp only [corr_sub, corr_add, corr_one, ink_sum, hx, ha] at hi
  rw [action, action, ← sub_eq_zero]
  have hs := congrArg₂ (· + ·) hi he
  rw [zero_add] at hs
  change _ - (corr (ink A) (ink A) t + corr (ink X) (ink X) t) = 0
  exact Eq.trans (by abel) hs

private theorem bin_one (hu : ∀ x, u x ≠ 4) (t : CyclicTime 29) :
    transitions u t (bin 1) =
      cross (mask u 1) (mask u 0) t + cross (mask u 2) (mask u 1) t +
        cross (mask u 3) (mask u 2) t := by
  simp only [transitions, cross, ← Finset.sum_add_distrib, mask]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (by decide : ∀ a b : ZMod 5, a ≠ 4 → b ≠ 4 → bin 1 a b =
    (if a = 1 then 1 else 0) * (if b = 0 then 1 else 0) +
    (if a = 2 then 1 else 0) * (if b = 1 then 1 else 0) +
    (if a = 3 then 1 else 0) * (if b = 2 then 1 else 0)) _ _ (hu _) (hu _)

theorem from_bin (h : Low u v s) :
    Directed (places u 0) (places u 1) (places u 2)
      (places (reflected s v) 2) (places (reflected s v) 3) := by
  refine directed h.aligned (fun t => ?_)
  have hu := missing_four h.left
  have hv := missing_four h.right
  have hw : ∀ i, reflected s v i ≠ 4 := fun _ => hv _
  have hx := h.tests.1.bin_zero (by decide : (1 : ZMod 5) ≠ 0) (Multiplicative.ofAdd t)
  rw [bin_one hu, bin_one hv,
    ← cross_reflected s (mask v 0) (mask v 1), ← cross_reflected s (mask v 1) (mask v 2),
    ← cross_reflected s (mask v 2) (mask v 3)] at hx
  simp only [Twin.word_cross, Twin.word_mask, Twin.word_reflected] at hx
  rw [Twin.complement hu 3 0 (by decide), Twin.complement hw 0 3 (by decide), h.same] at hx
  exact hx

end ConductorDescent.Unequal
