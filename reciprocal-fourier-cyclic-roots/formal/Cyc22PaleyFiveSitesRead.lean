module

public import Cyc22PaleyFiveSpike
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem five_site_axes {h x y z : F} (hx : h ≠ x) (hy : h ≠ y) (hz : h ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ReverseAxes (x-h) (y-h) (z-h) :=
  ⟨sub_ne_zero.mpr hx.symm,sub_ne_zero.mpr hy.symm,sub_ne_zero.mpr hz.symm,
    fun e => hxy (five_shift_cancel h e),fun e => hxz (five_shift_cancel h e),
    fun e => hyz (five_shift_cancel h e)⟩

/-- Select two different minus sites even when D has a third site.
The choice is used for each moment of the one relation. -/
theorem five_sites_read {C D : Keys} (hc : C.card = 3) (hd : 1 < D.card)
    (hp : Disjoint C D) :
    ∃ h ∈ C, ∃ x ∈ C, ∃ y ∈ C, ∃ u ∈ D, ∃ v ∈ D,
      FiveSites (x-h) (y-h) (u-h) (v-h) := by
  obtain ⟨h,x,y,hhx,hhy,hxy,he⟩ := reverse_three hc
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp hd
  have hh : h ∈ C := by rw [he]; simp
  have hx : x ∈ C := by rw [he]; simp
  have hy : y ∈ C := by rw [he]; simp
  have hn (i : F) (hi : i ∈ C) (j : F) (hj : j ∈ D) : i ≠ j :=
    fun e => Finset.disjoint_left.mp hp hi (e.symm ▸ hj)
  refine ⟨h,hh,x,hx,y,hy,u,hu,v,hv,⟨?_,?_,fun e => huv (five_shift_cancel h e)⟩⟩
  · exact five_site_axes hhx hhy (hn h hh u hu) hxy (hn x hx u hu) (hn y hy u hu)
  · exact five_site_axes hhx hhy (hn h hh v hv) hxy (hn x hx v hv) (hn y hy v hv)

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
