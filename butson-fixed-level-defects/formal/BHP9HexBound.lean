module

public import Mathlib.Analysis.Complex.Basic

import BHP9HexMatching
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

noncomputable section
namespace BHP9.Hexagon
open scoped ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem budget (six : Fintype.card I = 6) (i : I) (f : I → ℝ)
    (cap : ∀ k, f k ≤ 36)
    (rare : ∀ k l, k ≠ i → l ≠ i → k ≠ l → 16 < f k → 16 < f l → False) :
    ∑ k, f k ≤ 136 := by
  have pivot : ∃ k : I, ∀ l, l ≠ i → l ≠ k → f l ≤ 16 := by
    by_cases h : ∃ k, k ≠ i ∧ 16 < f k
    · obtain ⟨k,hk,hi⟩ := h
      exact ⟨k,fun l hl ne => le_of_not_gt (rare k l hk hl ne.symm hi)⟩
    · exact ⟨i,fun l hl _ => le_of_not_gt fun g => h ⟨l,hl,g⟩⟩
  obtain ⟨k,hk⟩ := pivot
  calc
    _ ≤ ∑ l : I, ((16:ℝ) + (if i=l then 20 else 0) + (if k=l then 20 else 0)) := by
      refine Finset.sum_le_sum fun l _ => ?_
      by_cases e : i=l
      · rw [ite_eq_left e]
        split <;> linarith [cap l]
      by_cases g : k=l
      · rw [ite_eq_right e,ite_eq_left g]
        linarith [cap l]
      rw [ite_eq_right e,ite_eq_right g,add_zero,add_zero]
      exact hk l (Ne.symm e) (Ne.symm g)
    _ = 136 := by norm_num [Finset.sum_add_distrib,six]

theorem bound (H : Matrix I I ℂ) (six : Fintype.card I = 6)
    (ht : ∀ i j, H i j ^ 12 = 1) (flat : ∀ i j, H i j * conj (H i j) = 1)
    (off : ∀ i k, i ≠ k → (∑ j : I, H i j * conj (H k j)) = 0) :
    (∑ i : I, ∑ k : I, Complex.normSq (∑ j : I, (H i j * conj (H k j))^2)) ≤ 816 := by
  let z := Complex.exp (2 * Real.pi * Complex.I / (12 : ℕ))
  have hz : IsPrimitiveRoot z 12 := Complex.isPrimitiveRoot_exp 12 (by decide)
  let r (i k j : I) := H i j * conj (H k j)
  have roots (i k j : I) : r i k j ^ 12 = 1 := by
    simp only [r,mul_pow,← map_pow,ht,map_one,one_mul]
  have read (i k : I) := row hz six (r i k) (roots i k)
  have cross (i k l : I) (ne : k ≠ l) : ∑ j, r i k j * conj (r i l j) = 0 := by
    rw [← off l k ne.symm]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc
      _ = H i j * conj (H i j) * (H l j * conj (H k j)) := by
        simp only [r,map_mul,starRingEnd_self_apply]
        ring
      _ = _ := by rw [flat,one_mul]
  calc
    _ ≤ ∑ _i : I, (136:ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      apply budget six i (fun k => Complex.normSq (∑ j : I, (r i k j)^2)) (fun k => (read i k).1)
      intro k l hk hl ne h₁ h₂
      exact matching hz six (r i k) (r i l)
        ((read i k).2 (off i k hk.symm) h₁) ((read i l).2 (off i l hl.symm) h₂)
        (off i k hk.symm) (off i l hl.symm) (cross i k l ne)
    _ = 816 := by norm_num [six]

end BHP9.Hexagon
