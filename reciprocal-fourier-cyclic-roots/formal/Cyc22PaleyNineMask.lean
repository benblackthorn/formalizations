module

public import Cyc22PaleyNineChannel
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

theorem actual_nine_shape {q : C22ProjectiveRoot} {U V : Shore}
    (hp : (U,V) ∈ positiveSites q 7 9) :
    U.card = 7 ∧ majority U = 6 ∧ majority V = 5 ∧ doubles V = 0 ∧
      (c22OrderedFourierMinor q U V).rank < U.card := by
  obtain ⟨hs,hf,hl⟩ := Finset.mem_filter.mp hp
  obtain ⟨hu,hv⟩ := mem_shape.mp hs
  change U.card = 7 at hu
  change V.card = 9 at hv
  obtain ⟨ha,hb,_⟩ := split_numbers U
  obtain ⟨hd,he,_⟩ := split_numbers V
  obtain ⟨ht,h₁,h₂⟩ := positive_bounds (U := U) (V := V) (q := q) (by omega) hf hl
  simp only [loss_sites] at hl
  have hk : (c22OrderedFourierMinor q U V).rank < U.card := by omega
  have hn : bandMinority U ≤ bandMinority V := by omega
  have hm : majority V < majority U := by omega
  omega

theorem actual_nine_keys {U V : Shore} (hu : U.card = 7) (hv : V.card = 9)
    (ha : majority U = 6) (hd : majority V = 5) (hr : doubles V = 0) :
    RowSixOne (keys U 0) (keys U 1) ∧
      (TwoKeys (keys V 0) (keys V 1) ∨ TwoKeys (keys V 1) (keys V 0)) := by
  have h₁ := key_total U
  have h₂ := key_majority U
  have h₃ := key_total V
  have h₄ := key_majority V
  have h₅ : Disjoint (keys V 0) (keys V 1) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp ((key_inter V).trans hr))
  refine ⟨by unfold RowSixOne; omega,?_⟩
  by_cases h : (keys V 0).card = 5
  · exact .inl ⟨h,by omega,h₅⟩
  · exact .inr ⟨by omega,by omega,h₅.symm⟩

theorem pack_sub {V : Shore} {E L : Keys} (he : keys V 0 ⊆ E) (hl : keys V 1 ⊆ L) :
    V ⊆ pack E L := by
  intro i hi
  have hs := site_key i
  rcases parity_cases (c22ActualSiteParity i) with h|h
  · rw [h] at hs
    have ht : c22ActualSiteResidue i ∈ keys (pack E L) 0 := by
      rw [pack_even]
      exact he (mem_keys.mpr (by rw [hs]; exact hi))
    have hh := mem_keys.mp ht
    rwa [hs] at hh
  · rw [h] at hs
    have ht : c22ActualSiteResidue i ∈ keys (pack E L) 1 := by
      rw [pack_odd]
      exact hl (mem_keys.mpr (by rw [hs]; exact hi))
    have hh := mem_keys.mp ht
    rwa [hs] at hh

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
