module

public import Cyc22PaleySixFieldSigns
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

/-- Two nonzero parameters distinct even up to negation. -/
abbrev Separate (a b : F) : Prop := a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b

theorem separate_sites (a b : F) (hs : Separate a b) :
    0 ∉ ({a,-a,b,-b} : Keys) ∧ a ∉ ({-a,b,-b} : Keys) ∧
    -a ∉ ({b,-b} : Keys) ∧ b ∉ ({-b} : Keys) := by
  have hn : ∀ x : F, x ≠ 0 → x ≠ -x := by decide
  obtain ⟨ha,hb,hab,han⟩ := hs
  have hm : -a ≠ b := fun e => han (by simpa only [neg_neg] using congrArg Neg.neg e)
  have hu : -a ≠ -b := fun e => hab (by simpa only [neg_neg] using congrArg Neg.neg e)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
  exact ⟨⟨ha.symm,(neg_ne_zero.mpr ha).symm,hb.symm,(neg_ne_zero.mpr hb).symm⟩,
    ⟨hn _ ha,hab,han⟩,⟨hm,hu⟩,hn _ hb⟩

theorem separate_card (a b : F) (hs : Separate a b) :
    ({0,a,-a,b,-b} : Keys).card = 5 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := separate_sites a b hs
  rw [Finset.card_insert_of_notMem h₀,Finset.card_insert_of_notMem h₁,
    Finset.card_insert_of_notMem h₂,Finset.card_insert_of_notMem h₃,Finset.card_singleton]

theorem two_radii {S : Keys} (hc : S.card = 5) (hz : 0 ∈ S) (hn : ∀ t ∈ S, -t ∈ S) :
    ∃ a b : F, Separate a b ∧ S = {0,a,-a,b,-b} := by
  obtain ⟨a,ha,h₁⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({0} : Keys).card < S.card by rw [hc]; decide)
  obtain ⟨b,hb,h₂⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({0,a,-a} : Keys).card < S.card by
      rw [hc]
      exact lt_of_le_of_lt Finset.card_le_three (by decide))
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h₁ h₂
  have hs : Separate a b := ⟨h₁,h₂.1,Ne.symm h₂.2.1,
    fun h => h₂.2.2 (by rw [h,neg_neg])⟩
  refine ⟨a,b,hs,Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact hz
    · exact ha
    · exact hn a ha
    · exact hb
    · exact hn b hb
  · rw [separate_card a b hs,hc]

theorem tone_inj {d : F} (hd : d ≠ 0) (w : F) : Function.Injective (tones d w) :=
  fun _ _ e => five_shift_cancel w (mul_left_cancel₀
    (mul_ne_zero (show (2:F) ≠ 0 by decide) hd) e)

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
