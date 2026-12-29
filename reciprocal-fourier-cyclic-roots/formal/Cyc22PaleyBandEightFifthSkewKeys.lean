module

public import Cyc22PaleyBandEightFifthSkewCut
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

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

variable {x d t : F}

theorem scaled_ne {a b : F} (hd : d ≠ 0) (h : a ≠ b) : a*d ≠ b*d :=
  fun he => h (mul_right_cancel₀ hd he)

theorem hollow_unique (hd : d ≠ 0) :
    2*d ≠ d ∧ 2*d ≠ -(3*d) ∧ d ≠ -(3*d) := by
  have hr : (-3:F)*d = -(3*d) := neg_mul _ _
  rw [← hr]
  exact ⟨by simpa using scaled_ne hd (by decide : (2:F) ≠ 1),
    scaled_ne hd (by decide),by simpa using scaled_ne hd (by decide : (1:F) ≠ -3)⟩

theorem hollow_card (hd : d ≠ 0) : (hollow d).card = 3 := by
  obtain ⟨ha,hb,hc⟩ := hollow_unique hd
  exact Finset.card_eq_three.mpr ⟨_,_,_,ha,hb,hc,rfl⟩

theorem hollow_index (ht : t ∈ hollow d) :
    ∃ i : F, t = i*d ∧ (i=2 ∨ i=1 ∨ i= -3) := by
  rcases hollow_mem.mp ht with rfl|rfl|rfl
  · exact ⟨2,rfl,.inl rfl⟩
  · exact ⟨1,(one_mul _).symm,.inr (.inl rfl)⟩
  · exact ⟨-3,(neg_mul _ _).symm,.inr (.inr rfl)⟩

theorem ink_index (ht : t ∈ ink d) :
    ∃ i : F, t = i*d ∧ (i=4 ∨ i=3 ∨ i= -1) := by
  rcases ink_mem.mp ht with rfl|rfl|rfl
  · exact ⟨4,rfl,.inl rfl⟩
  · exact ⟨3,rfl,.inr (.inl rfl)⟩
  · exact ⟨-1,(neg_one_mul _).symm,.inr (.inr rfl)⟩

theorem skew_sides (hx : x ≠ 0) (hd : d ≠ 0) :
    Sides (paired x) (hollow d) (ink d) := by
  have h3 : 3*x ≠ 0 := mul_ne_zero (by decide) hx
  refine ⟨paired_card hx,?_,hollow_card hd,by rw [ink,move_card,hollow_card hd],?_⟩
  · rw [paired_mem]
    simp [hx.symm,h3.symm,(neg_ne_zero.mpr hx).symm,(neg_ne_zero.mpr h3).symm]
  · apply Finset.disjoint_left.mpr
    intro v hv hn
    obtain ⟨i,hi,ha⟩ := hollow_index hv
    obtain ⟨j,hj,hb⟩ := ink_index hn
    have he : i = j := mul_right_cancel₀ hd (hi.symm.trans hj)
    subst j
    rcases ha with rfl|rfl|rfl <;> revert hb <;> decide

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
