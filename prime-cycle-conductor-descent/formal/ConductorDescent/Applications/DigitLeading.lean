module

public import ConductorDescent.Applications.DigitBasis
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Where a nonzero solution can end

The last nonzero coordinate of a homogeneous solution is
necessarily a free column. A solution supported entirely
on an initial block with no free columns must be zero.
-/

public section

namespace ConductorDescent.DigitCheck

variable {w p n k m : ℕ} {M : ℕ → Lanes} {x : Word}

theorem last_nonzero (h : ∃ i < n, x i ≠ 0) :
    ∃ j < n, x j ≠ 0 ∧ ∀ i < n, j < i → x i = 0 := by
  let s := (Finset.range n).filter fun i => x i ≠ 0
  obtain ⟨i, hi, hx⟩ := h
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hx⟩⟩
  obtain ⟨hl, hn⟩ := Finset.mem_filter.mp (s.max'_mem hs)
  refine ⟨s.max' hs, Finset.mem_range.mp hl, hn, fun j hj he => ?_⟩
  by_contra hh
  exact he.not_ge (s.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hh⟩))

theorem Satisfies.last_free (h : Satisfies w p n m M x) (hp : p < w) {j : ℕ}
    (hj : j < n) (hx : x j ≠ 0) (he : ∀ i < n, j < i → x i = 0) :
    coeff w p j (pivot w n m M j) = 0 := by
  by_contra hn
  have hc : score w p n (pivot w n m M j) x = 0 := (h.clear hp j).normal hp j
  rw [score, Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr hj)] at hc
  · rw [pivot_monic hp hj hn, one_mul] at hc
    exact hx hc
  intro i hi hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [pivot_lower hp hj hlt, zero_mul]
  rw [he i (Finset.mem_range.mp hi) hgt, mul_zero]

theorem Satisfies.leading (h : Satisfies w p n m M x) (hp : p < w)
    (hf : (tally w (pivot w n m M) k 0).testBit p = true)
    (hx : ∃ i < n, x i ≠ 0) : ∃ i < n, k ≤ i ∧ x i ≠ 0 := by
  obtain ⟨j, hj, hn, he⟩ := last_nonzero hx
  refine ⟨j, hj, ?_, hn⟩
  by_contra! hl
  have ht := free_lt hl (h.last_free hp hj hn he)
  rw [(tally_bit hp).mp hf] at ht
  exact (Nat.not_lt_zero _ ht).elim

theorem Satisfies.scale (h : Satisfies w p n m M x) (a : ZMod 5) :
    Satisfies w p n m M (fun i => a * x i) := by
  intro i hi
  rw [score]
  simp_rw [mul_left_comm _ a, ← Finset.mul_sum]
  rw [← score, h i hi, mul_zero]

end ConductorDescent.DigitCheck
