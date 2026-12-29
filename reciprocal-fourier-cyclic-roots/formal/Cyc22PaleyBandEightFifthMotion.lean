module

public import Cyc22PaleyBandEightFifthCoset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.BigOperators.Ring.Finset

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

variable {t e : F}

theorem times_sign (he : Polarity e) (ht : Polarity t) : Polarity (e*t) := by
  rcases ht with rfl|rfl
  · rwa [mul_one]
  · rw [mul_neg,mul_one]
    exact flip_sign he

theorem scale5 (he : Polarity e) (ht : t ≠ 0) :
    (layer5 e).image (fun x => x*t) = layer5 (e*t^5) := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    rw [mem_layer5,mul_pow,mem_layer5.mp hx]
  · have hi : Function.Injective (fun x : F => x*t) := fun _ _ h => mul_right_cancel₀ ht h
    rw [Finset.card_image_of_injective _ hi,layer5_card he,
      layer5_card (times_sign he (fifth_sign _ ht))]

theorem sum5 (he : Polarity e) : ∑ x ∈ layer5 e, x = 0 := by
  have h : ¬ layer5 1 ⊆ ({1} : Keys) := by
    intro hs
    have hc := Finset.card_le_card hs
    rw [layer5_card (Or.inl rfl),Finset.card_singleton] at hc
    omega
  have hr' : ∃ r ∈ layer5 1, r ∉ ({1} : Keys) := by
    by_contra hh
    apply h
    intro x hx
    by_contra hn
    exact hh ⟨x,hx,hn⟩
  obtain ⟨r,hr,h₁⟩ := hr'
  have hn : r ≠ 0 := fun h₀ => outside (Or.inl rfl) (h₀ ▸ hr)
  have hi : Function.Injective (fun x : F => x*r) := fun _ _ h => mul_right_cancel₀ hn h
  have hm := scale5 he hn
  rw [mem_layer5.mp hr,mul_one] at hm
  have hu : (∑ x ∈ layer5 e, x)*r = ∑ x ∈ layer5 e, x := by
    calc
      _ = ∑ x ∈ (layer5 e).image (fun x => x*r), x := by
        rw [Finset.sum_image hi.injOn,Finset.sum_mul]
      _ = _ := by rw [hm]
  have he' : r ≠ 1 := fun hh => h₁ (Finset.mem_singleton.mpr hh)
  exact (mul_eq_zero.mp (show (∑ x ∈ layer5 e, x)*(r-1)=0 by
    rw [mul_sub,hu,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr he')

theorem shift_sum (y : F) (he : Polarity e) :
    (∑ x ∈ move y (layer5 e), x) = 5*y := by
  have hi : Function.Injective (fun x : F => y+x) := fun _ _ h => add_left_cancel h
  rw [move,Finset.sum_image hi.injOn,Finset.sum_add_distrib,sum5 he,add_zero,
    Finset.sum_const,layer5_card he,nsmul_eq_mul]; norm_num

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
