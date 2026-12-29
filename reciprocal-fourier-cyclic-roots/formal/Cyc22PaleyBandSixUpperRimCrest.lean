module

public import Cyc22PaleyBandSixUpperRimShelf
public import Cyc22PaleyBandSixSkewCount
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Prod

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

namespace Rim

open Tied

variable {M : Keys} {l : F}

theorem crest_trace (h : Quintic M 0 (8*l^2) (5*l^3) (8*l^4) 0)
    {x : F} (hx : x ∈ M) :
    x = 0 ∨ x = l ∨ x = 2*l ∨ x = 3*l ∨ x = 5*l := by
  have e : x*(x-l)*(x-2*l)*(x-3*l)*(x-5*l) = 0 := by
    calc
      _ = x^5+8*l^2*x^3+5*l^3*x^2+8*l^4*x := by
        refine Reduce.eleven (-l*x^4+3*l^2*x^3-6*l^3*x^2+2*l^4*x) ?_
        ring
      _ = 0 := by rw [h x hx]; ring
  simpa only [mul_eq_zero,sub_eq_zero,or_assoc] using e

theorem tilt_entry (z : F) {u : F} (hu : u ≠ 0) (r : Bool) (hm : M.card = 5)
    (hl : l ≠ 0) (h : Quintic M 0 (8*l^2) (5*l^3) (8*l^4) 0) :
    facing (arcs z u M) {z} r ∈ Finset.univ.image Skew.tilted := by
  obtain ⟨i,hi⟩ := step_onto _ (mul_ne_zero hl hu)
  have e : arcs z u M = arcs z (step i) Skew.crest := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Skew.crest_size,arc_card z hu,hm])
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    rw [hi]
    simp only [arcs,Skew.crest,Finset.image_insert,Finset.image_singleton,Finset.mem_insert,
      Finset.mem_singleton]
    rcases crest_trace h hx with rfl|rfl|rfl|rfl|rfl
    · exact .inl (by ring)
    · exact .inr (.inl (by ring))
    · exact .inr (.inr (.inl (by ring)))
    · exact .inr (.inr (.inr (.inl (by ring))))
    · exact .inr (.inr (.inr (.inr (by ring))))
  rw [e]
  exact Finset.mem_image.mpr ⟨(z,i,r),Finset.mem_univ _,rfl⟩

theorem skew_entry (z k : F) (i : Fin 5) (r t : Bool) (hm : M.card = 5)
    (hl : l ≠ 0) (h : Quintic M 0 (8*l^2) (5*l^3) (8*l^4) 0) :
    (facing (arcs z (fourRay i)⁻¹ M) {z} r,
      facing (arcs k (fourRay i) Skew.poles) (shorter k (fourRay i)) t) ∈ Skew.family := by
  rw [Skew.family,Finset.mem_product]
  exact ⟨tilt_entry z (inv_ne_zero (four_ray_ne i)) r hm hl h,
    Finset.mem_image.mpr ⟨(k,i,t),Finset.mem_univ _,rfl⟩⟩

end Rim

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
