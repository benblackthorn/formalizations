module

import Cyc22SixColumnSign
public import Cyc22PaleyBandSixUpperEvenRoots
public import Cyc22PaleyBandSixCubicRows
public import Cyc22PaleyBandSixFibres
public import Cyc22PaleyNineMask
import Mathlib.Data.Finset.Image

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns
  renaming choice → opposite_or_equal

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

namespace Return

variable {M : Keys}

theorem small {x : F} (h : (x^2-1)*(x^2-9) = 0) : x ∈ ({3,-3,1,-1} : Keys) := by
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rcases mul_eq_zero.mp h with hx|hx
  · have e : x^2 = (1:F)^2 := (sub_eq_zero.mp hx).trans (one_pow _).symm
    exact .inr (.inr (opposite_or_equal e))
  · have e : x^2 = (3:F)^2 := (sub_eq_zero.mp hx).trans (by ring)
    rcases opposite_or_equal e with e|e
    · exact .inl e
    · exact .inr (.inl e)

theorem short_roots (h : Quartic M 0 1 0 9) {x : F} (hx : x ∈ M) :
    (x^2-1)*(x^2-9) = 0 := by
  calc
    _ = x^4+x^2+9-11*x^2 := by ring
    _ = 0 := by rw [h x hx,show (11:F)=0 by decide]; ring

theorem small_row (s : F) (i : Fin 5) (b : Bool) (hm : M.card = 4)
    (h : Quartic M 0 1 0 9) :
    facing (arcs s (fourRay i) M) (shorter s (fourRay i)) b ∈ Finset.univ.image Cubic.row := by
  have he : M = {3,-3,1,-1} := Finset.eq_of_subset_of_card_le
    (fun _ hx => small (short_roots h hx)) (by rw [hm]; decide)
  rw [he,← Cubic.shell_read]
  exact Finset.mem_image.mpr ⟨(s,i,b),Finset.mem_univ _,rfl⟩

theorem long_row (s : F) (i : Fin 5) (b : Bool) (hm : M.card = 4)
    (h : ∀ x ∈ M, x*(x^2-1)*(x^2-9) = 0) :
    facing (arcs s (fourRay i) M) (shorter s (fourRay i)) b ∈ Finset.univ.biUnion cut := by
  have h₀ : M ⊆ Five.normC := by
    intro t ht
    have e := h t ht
    rw [mul_assoc] at e
    rcases mul_eq_zero.mp e with h₁|h₁
    · rw [h₁]
      exact Finset.mem_insert_self _ _
    · have a := small h₁
      simp only [Five.normC,Finset.mem_insert,Finset.mem_singleton] at a ⊢
      rcases a with h'|h'|h'|h' <;> simp [h']
  have hh : arcs s (fourRay i) M ⊆ longer s (fourRay i) := by
    rw [← long_read]
    intro y hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    exact arc_mem s (fourRay i) (h₀ hv)
  rw [Finset.mem_biUnion]
  refine ⟨(s,i,b),Finset.mem_univ _,?_⟩
  rw [cut,Finset.mem_powersetCard]
  constructor
  · cases b <;> simp only [facing,colMask]
    · exact pack_sub (by rw [pack_even]; exact hh)
        (by rw [pack_odd])
    · exact pack_sub (by rw [pack_even])
        (by rw [pack_odd]; exact hh)
  · rw [(facing_stats _ _ _).1,arc_card s (four_ray_ne i),hm,short_size]

end Return

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
