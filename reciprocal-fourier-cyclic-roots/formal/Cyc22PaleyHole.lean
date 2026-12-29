module

public import Cyc22PaleySaturation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

variable {C D : Keys} {h : F}

theorem OneHole.other_colour (a : OneHole C D h) {c : Bool}
    (he : recentre h C = colour c) : recentre h D = colour (!c) := by
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    have hn : i ≠ 0 := by
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
      intro e
      have hh : h ∈ C ∪ D := Finset.mem_union.mpr (.inr (sub_eq_zero.mp e ▸ hu))
      rw [a.all_but] at hh
      exact Finset.notMem_erase h _ hh
    have hf : i ∈ colour c ∪ colour (!c) := by
      rw [colour_partition]
      exact Finset.mem_erase.mpr ⟨hn,Finset.mem_univ _⟩
    exact (Finset.mem_union.mp hf).resolve_left
      (fun e => Finset.disjoint_left.mp a.balanced.apart (he.symm ▸ e) hi)
  · rw [a.balanced.neg,colour_card]

theorem colour_hole (h : F) (c : Bool) :
    OneHole (unshift h (colour c)) (unshift h (colour (!c))) h := by
  refine ⟨by rw [unshift_card,colour_card],by rw [unshift_card,colour_card],?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨v,hv,e⟩ := Finset.mem_image.mp hj
    exact Finset.disjoint_left.mp (colour_apart c) hu ((add_right_cancel e) ▸ hv)
  apply Finset.ext
  intro i
  rw [unshift,unshift,← Finset.image_union,colour_partition,Finset.mem_image,
    Finset.mem_erase,and_iff_left (Finset.mem_univ _)]
  constructor
  · rintro ⟨u,hu,rfl⟩ e
    exact (Finset.mem_erase.mp hu).1 (add_right_cancel (e.trans (zero_add h).symm))
  · intro e
    exact ⟨i-h,Finset.mem_erase.mpr ⟨sub_ne_zero.mpr e,Finset.mem_univ _⟩,sub_add_cancel _ _⟩

theorem spectrum_colour (w : ℂ) (c b : Bool) {t : F} (ht : t ∈ colour b) :
    spectrum w (colour c) (colour (!c)) t =
      (∑ i ∈ colour (c != b), w^i.val) - ∑ i ∈ colour ((!c) != b), w^i.val := by
  have hn : t ≠ 0 := fun e => colour_nz b (e ▸ ht)
  have hi : Function.Injective (fun u : F => u*t) := fun _ _ e => mul_right_cancel₀ hn e
  have he (a : Bool) :
      (∑ u ∈ colour a, w^(u*t).val) = ∑ i ∈ colour (a != b), w^i.val := by
    rw [← colour_push a b t ht,pushed,Finset.sum_image hi.injOn]
  rw [Legendre.Kary.Signed.C22PrimeNewton.spectrum,he c,he (!c)]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
