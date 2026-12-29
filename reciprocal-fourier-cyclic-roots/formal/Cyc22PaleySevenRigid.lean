module

public import Cyc22PaleySevenPairs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Int.Cast.Lemmas

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField

variable {q : C22ProjectiveRoot} {a b : F} {Z : Keys} {A B C T : ℂ}

theorem ToneFit.coefficients (h : ToneFit q a b Z A B C T) (hc : Z.card = 5) :
    B = 0 ∧ C = 0 := by
  by_contra he
  have hn : B ≠ 0 ∨ C ≠ 0 := by
    by_cases hb : B = 0
    · exact .inr fun ht => he ⟨hb,ht⟩
    exact .inl hb
  have hs : Z.erase 0 ⊆ (Z ∩ colour false) ∪ (Z ∩ colour true) := by
    intro x hx
    obtain ⟨h₀,hx'⟩ := Finset.mem_erase.mp hx
    obtain ⟨e,ha⟩ := colour_cover x h₀
    cases e
    · exact Finset.mem_union.mpr (.inl (Finset.mem_inter.mpr ⟨hx',ha⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_inter.mpr ⟨hx',ha⟩))
  have ht := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have hp := h.two_per_sign hn false
  have hm := h.two_per_sign hn true
  have ho : 0 ∈ Z := by
    by_contra hu
    rw [Finset.erase_eq_of_notMem hu] at ht
    omega
  rw [Finset.card_erase_of_mem ho] at ht
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp
    (show 1 < (Z ∩ colour false).card by omega)
  obtain ⟨z,hz,w,hw,hzw⟩ := Finset.one_lt_card.mp
    (show 1 < (Z ∩ colour true).card by omega)
  exact h.no_two_pairs hn ho hx hy hz hw hxy hzw

theorem ToneFit.rigid (h : ToneFit q a b Z A B C T) (hc : Z.card = 5) :
    ∃ e, Z = colour e := by
  obtain ⟨hb,hd⟩ := h.coefficients hc
  obtain ⟨x,hx,hn⟩ := Finset.exists_mem_ne (show 1 < Z.card by omega) 0
  obtain ⟨e,he⟩ := colour_cover x hn
  refine ⟨e,Finset.eq_of_subset_of_card_le ?_ (by rw [colour_card,hc])⟩
  intro y hy
  apply sign_class e x he y
  have ht : (signedDigit x : ℂ) = (signedDigit y : ℂ) := by
    apply mul_left_cancel₀ h.amp
    rw [h.eval x hx,h.eval y hy,hb,hd]
    simp
  exact Int.cast_injective ht

end SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
