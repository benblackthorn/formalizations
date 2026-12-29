module

public import Cyc22ReverseChart

/-! The chart is derived from the original two omissions, without selecting an orbit. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- M is the five-site layer; N the four-site layer. -/
structure Layout (M N : Finset F) : Prop where
  large : M.card = 5
  small : N.card = 4
  apart : Disjoint M N
  cover : ∀ x, x ∈ M ∪ N ↔ x ≠ 1 ∧ x ≠ -1

variable {M N : Finset F}

private theorem at_holes (hc : (M ∪ N).card = 9) :
    ∃ r d : F, d ≠ 0 ∧ ∀ x : F, r+d*x ∈ M ∪ N ↔ x ≠ 1 ∧ x ≠ -1 := by
  have hh : ((Finset.univ : Finset F) \ (M ∪ N)).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      show Fintype.card F = 11 from ZMod.card 11, hc]
  obtain ⟨j,k,hjk,hpair⟩ := Finset.card_eq_two.mp hh
  let r := (j+k)/2
  let d := (j-k)/2
  have h₂ : (2 : F) ≠ 0 := by decide
  have hd : d ≠ 0 := div_ne_zero (sub_ne_zero.mpr hjk) h₂
  have hi := (chart_bijective r hd).1
  have h₀ : r+d*1 = j := by
    apply mul_right_cancel₀ h₂
    unfold r d
    rw [add_mul, mul_one, div_mul_cancel₀ _ h₂, div_mul_cancel₀ _ h₂]
    ring
  have h₁ : r+d*(-1) = k := by
    apply mul_right_cancel₀ h₂
    unfold r d
    rw [mul_neg_one, ← sub_eq_add_neg, sub_mul,
      div_mul_cancel₀ _ h₂, div_mul_cancel₀ _ h₂]
    ring
  refine ⟨r,d,hd,fun x => ?_⟩
  have he : r+d*x ∉ M ∪ N ↔ x = 1 ∨ x = -1 := by
    have h : r+d*x ∈ (Finset.univ : Finset F) \ (M ∪ N) ↔
        r+d*x ∈ (Finset.univ : Finset F) ∧ r+d*x ∉ M ∪ N := Finset.mem_sdiff
    simp only [hpair, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, true_and,
      ← h₀, ← h₁] at h
    exact h.symm.trans (or_congr hi.eq_iff hi.eq_iff)
  constructor
  · intro hx
    exact ⟨fun h => (he.mpr (.inl h)) hx, fun h => (he.mpr (.inr h)) hx⟩
  rintro ⟨hx,hy⟩
  by_contra bad
  exact (he.mp bad).elim hx hy

theorem normalized_layout (hm : M.card = 5) (hn : N.card = 4)
    (hc : (M ∪ N).card = 9) :
    ∃ r d : F, d ≠ 0 ∧ Layout (pulled r d M) (pulled r d N) := by
  obtain ⟨r,d,hd,h⟩ := at_holes hc
  have hap : Disjoint M N := by
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
    have hm' := Finset.card_union_add_card_inter M N
    omega
  refine ⟨r,d,hd,⟨(pulled_card r M hd).trans hm,(pulled_card r N hd).trans hn,?_,?_⟩⟩
  · exact Finset.disjoint_left.mpr fun _ hx hy =>
      Finset.disjoint_left.mp hap (mem_pulled.mp hx) (mem_pulled.mp hy)
  intro x
  rw [Finset.mem_union, mem_pulled, mem_pulled, ← Finset.mem_union, h]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse

end
