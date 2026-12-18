module

public import ConductorDescent.Applications.BandCode
public import ConductorDescent.Applications.BandSpans
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Testing the recoded displacements

A constant pooled count of edges at the same endpoint would
give all divisibilities for the two recoded words.
-/

public section

namespace ConductorDescent.HeightFactors

open Motion Crossings

variable {U V : Heights} {a b : ℤ} {w : ℕ}

private theorem reverse (U : Heights) (d : ℤ) (t : CyclicTime 29) :
    (∑ i, if difference U t i = -d then (1 : ZMod 5) else 0) =
      ∑ i, if difference U t⁻¹ i = d then 1 else 0 := by
  rw [← Equiv.sum_comp (Equiv.mulRight t)
    (fun i => if difference U t⁻¹ i = d then (1 : ZMod 5) else 0)]
  simp only [Equiv.coe_mulRight, difference, mul_inv_cancel_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : U i - U (i * t) = -d ↔ U (i * t) - U i = d := by omega
  simp only [he]

private theorem second (h : Band U a w) (t : CyclicTime 29) :
    (∑ i, if difference (ends U a w) t i = 2 then (1 : ZMod 5) else 0) = outer U a w t := by
  rw [h.outer_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := h.limits i
  have := h.limits (i * t)
  have := h.pos
  have he : difference (ends U a w) t i = 2 ↔ difference U t i = w := by
    simp only [difference, ends, code, sub_sub_sub_cancel_right]
    split_ifs <;> omega
  simp only [he]

private theorem sum_formula (h : Band U a w) (t : CyclicTime 29)
    (f : ℤ → ZMod 5) (hf : f 0 = 0) :
    (∑ i, f (difference (ends U a w) t i)) =
      f 1 * nextEnd U a w t + f (-1) * nextEnd U a w t⁻¹ +
      f 2 * outer U a w t + f (-2) * outer U a w t⁻¹ := by
  rw [nextEnd, nextEnd, ← second h, ← second h, ← reverse, ← reverse _ 2]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let d := difference (ends U a w) t i
  have e : d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 := by
    simp only [d, difference, ends, code, sub_sub_sub_cancel_right]
    split_ifs <;> decide
  rcases e with he | he | he | he | he <;> unfold d at he <;> simp [he, hf]

theorem recoded (h : Band U a w) (g : Band V b w) (hc : Counts 0 U V)
    (hn : ∀ t, sameEnd U a w t + sameEnd V b w t =
      sameEnd U a w 1 + sameEnd V b w 1) : Counts 0 (ends U a w) (ends V b w) := by
  have ho := extreme h g hc
  have he (t) : nextEnd U a w t + nextEnd V b w t = 0 := by
    rw [h.next_eq, g.next_eq]
    linear_combination -(hn t) - 2 * ho t
  refine ⟨ends_counts hc.first _ _, ends_counts hc.second _ _, fun f hf t => ?_⟩
  apply (ZMod.natCast_eq_zero_iff _ 5).mp
  simp only [Int.emod_zero, Nat.cast_add, Nat.cast_sum]
  let φ (x) : ZMod 5 := f x
  have hz : φ 0 = 0 := by simp only [φ, hf, Nat.cast_zero]
  change (∑ i, φ _) + (∑ i, φ _) = 0
  rw [sum_formula h t φ hz, sum_formula g t φ hz]
  linear_combination φ 1 * he t + φ (-1) * he t⁻¹ + φ 2 * ho t + φ (-2) * ho t⁻¹

end ConductorDescent.HeightFactors
