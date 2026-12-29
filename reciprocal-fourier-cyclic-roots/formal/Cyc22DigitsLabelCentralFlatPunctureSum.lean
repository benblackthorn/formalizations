module

public import Cyc22DigitsLabelCentralFlatFourBlocks
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

private theorem separate_blocks {A B : Keys} (hd : Disjoint A B) {n : ℕ}
    (hc : A.card = n+1) : A ≠ B := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < A.card by rw [hc]; exact Nat.succ_pos n)
  intro e
  exact Finset.disjoint_left.mp hd hx (e ▸ hx)

theorem half_size {k : F} (hk : k ≠ 0) : (diagonalHalf k).card = 2 :=
  halves zero_ne_one hk

theorem block_distinct :
    diagonalHalf 1 ∉ ({diagonalHalf (-1),largeFibre 0 1,smallFibre 0 1} : Finset Keys) ∧
    diagonalHalf (-1) ∉ ({largeFibre 0 1,smallFibre 0 1} : Finset Keys) ∧
    largeFibre 0 1 ∉ ({smallFibre 0 1} : Finset Keys) := by
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
  have hs : Disjoint (diagonalHalf 1) (diagonalHalf (-1)) :=
    (marks_disjoint 0 one_ne_zero).mono Finset.inter_subset_right Finset.inter_subset_right
  have hd (k m : F) : Disjoint (diagonalHalf k) (skewSites 0 1 m) :=
    (skew_separate 0 1 m).mono_left Finset.inter_subset_left
  have h₀ := half_size one_ne_zero
  have h₁ := half_size (neg_ne_zero.mpr one_ne_zero)
  exact ⟨⟨separate_blocks hs h₀,separate_blocks (hd _ _) h₀,separate_blocks (hd _ _) h₀⟩,
    ⟨separate_blocks (hd _ _) h₁,separate_blocks (hd _ _) h₁⟩,
    separate_blocks (skew_disjoint zero_ne_one) (large_size zero_ne_one)⟩

theorem Follows.puncture_sum {f : ℕ × ℕ → ℤ} {g : Keys → ℤ}
    (h : Follows g punctured f) :
    (∑ T ∈ keyPairs, g T) = 3 * f (0,0) + 3 * f (1,0) := by
  rw [Finset.sum_congr rfl h.puncture_prices,Finset.sum_comm]
  simp only [pair_sum]
  rw [fourBlocks,Finset.sum_insert block_distinct.1,Finset.sum_insert block_distinct.2.1,
    Finset.sum_insert block_distinct.2.2,Finset.sum_singleton,
    half_size one_ne_zero,half_size (neg_ne_zero.mpr one_ne_zero),
    large_size zero_ne_one,small_size zero_ne_one]
  norm_num [show Nat.choose 3 2 = 3 by decide,show Nat.choose 2 2 = 1 by decide]; ring

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
