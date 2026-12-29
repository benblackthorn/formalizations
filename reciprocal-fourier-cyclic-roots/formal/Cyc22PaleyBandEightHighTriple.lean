module

public import Cyc22PaleyBandEightHighFrame
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenSix

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField

/-- Centered three-point set with opposite nonzero candidates. -/
@[expose] def triple (h : F) : Keys := {0,h,-h}

theorem triple_card {h : F} (hh : h ≠ 0) : (triple h).card = 3 := by
  have h₀ : 0 ∉ dyad h := by
    simp [dyad,hh.symm,(neg_ne_zero.mpr hh).symm]
  change (insert 0 (dyad h)).card = 3
  rw [Finset.card_insert_of_notMem h₀,dyad_card hh]

theorem triple_roots {H : Keys} {B : F} (hc : Roots H 0 B 0)
    (ht : H.card = 3) : ∃ h : F, h ≠ 0 ∧ B = -h^2 ∧ H = triple h := by
  have he : ∃ h ∈ H, h ≠ 0 := by
    by_contra hn
    have hi : H ⊆ ({0} : Keys) := fun t hx =>
      Finset.mem_singleton.mpr (Classical.byContradiction fun h => hn ⟨t,hx,h⟩)
    have hf := Finset.card_le_card hi
    rw [ht,Finset.card_singleton] at hf
    omega
  obtain ⟨h,hx,hh⟩ := he
  have hb : B = -h^2 := by
    have hs := (hc h).mpr hx
    unfold cubic at hs
    apply mul_right_cancel₀ hh
    linear_combination hs
  refine ⟨h,hh,hb,?_⟩
  subst B
  ext x
  rw [← hc,show cubic 0 (-h^2) 0 x = x*(x-h)*(x-(-h)) by unfold cubic; ring]
  simp only [triple,mul_eq_zero,sub_eq_zero,Finset.mem_insert,Finset.mem_singleton,or_assoc]

theorem dyad_neg (h : F) : dyad (-h) = dyad h := by
  ext x
  simp only [dyad,neg_neg,Finset.mem_insert,Finset.mem_singleton,or_comm]

theorem dyad_square {d r : F} (he : d^2 = r^2) : dyad d = dyad r := by
  have hh : (d-r)*(d-(-r)) = 0 := by linear_combination he
  rcases mul_eq_zero.mp hh with h|h
  · rw [sub_eq_zero.mp h]
  · rw [sub_eq_zero.mp h,dyad_neg]

end SevenSix

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
