module

public import ConductorDescent.Applications.DifferenceCounts
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# A minimum in an interval is a unique table entry

Suppose two entries realize the same minimum of the transformed
differences. The two cross entries add to twice that minimum modulo
twenty-nine. All sums lie in the integer interval from zero to
twenty-eight, so both cross entries must also be minima.
-/

public section

namespace ConductorDescent

open DifferenceTests

private theorem small_add {x y : ZMod 29} (hx : x.val ≤ 14) (hy : y.val ≤ 14) :
    (x + y).val = x.val + y.val := by
  rw [ZMod.val_add, Nat.mod_eq_of_lt (by omega)]

variable {S T U : Finset (ZMod 29)} {a b d : ZMod 29}

private theorem cross_min (ha : a ≠ 0) (hd : d ∈ U)
    (hl : ∀ x ∈ U, (a * x + b).val ≤ 14)
    (hm : ∀ x ∈ U, (a * d + b).val ≤ (a * x + b).val)
    {r s : ZMod 29} (hr : r ∈ U) (hs : s ∈ U) (he : r + s = d + d) : r = d := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  have he' : (a * r + b) + (a * s + b) = (a * d + b) + (a * d + b) := by
    rw [add_add_add_comm, ← mul_add, he, mul_add, add_add_add_comm]
  have hv := congrArg ZMod.val he'
  rw [small_add (hl r hr) (hl s hs), small_add (hl d hd) (hl d hd)] at hv
  have := hm r hr
  have := hm s hs
  have h₁ : (a * r + b).val = (a * d + b).val := by omega
  exact mul_left_cancel₀ ha (add_right_cancel ((ZMod.val_injective _) h₁))

private theorem unique_corner (ha : a ≠ 0) (hd : d ∈ U)
    (hl : ∀ x ∈ U, (a * x + b).val ≤ 14)
    (hm : ∀ x ∈ U, (a * d + b).val ≤ (a * x + b).val)
    (h : differenceSet S T ⊆ U) : differenceCount S T d ≤ 1 := by
  apply Finset.card_le_one.mpr
  rintro ⟨x, y⟩ hu ⟨z, w⟩ hv
  obtain ⟨⟨hx, hy⟩, he⟩ := mem_differenceFibre.mp hu
  obtain ⟨⟨hz, hw⟩, hf⟩ := mem_differenceFibre.mp hv
  change x - y = d at he
  change z - w = d at hf
  have hr := h (mem_differenceSet.mpr ⟨w, hw, x, hx, rfl⟩)
  have hs := h (mem_differenceSet.mpr ⟨y, hy, z, hz, rfl⟩)
  have hc : x - w + (z - y) = d + d := by
    rw [show x - w + (z - y) = x - y + (z - w) by ring, he, hf]
  have ht := cross_min ha hd hl hm hr hs hc
  exact Prod.ext (sub_left_injective (ht.trans hf.symm))
    (sub_right_injective (he.trans ht.symm))

/-- If a nonempty set U fits in a short arc, some point of U has
multiplicity at most one in every difference table supported in U. -/
theorem sparse_corner (h : InArc U) (hne : U.Nonempty) :
    ∃ d ∈ U, ∀ S T, differenceSet S T ⊆ U → differenceCount S T d ≤ 1 := by
  obtain ⟨a, b, ha, hl⟩ := h
  obtain ⟨d, hd, hm⟩ := Finset.exists_min_image U (fun x => (a * x + b).val) hne
  exact ⟨d, hd, fun _ _ => unique_corner ha hd hl hm⟩

end ConductorDescent
