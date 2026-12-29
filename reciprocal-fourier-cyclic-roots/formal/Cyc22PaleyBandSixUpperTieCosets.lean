module

import Cyc22SixColumnSign
public import Cyc22PaleyBandSixUpperTieSplit
import Mathlib.Data.Finset.Card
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

namespace Tied

open Residues (squares direction)

theorem fifth_in {x : F} (h : x^5 = 1) : x ∈ squares := by
  have e : (x-1)*(x-3)*(x-9)*(x-5)*(x-4) = 0 := by
    calc
      _ = x^5-1 := by
        refine Reduce.eleven (-2*x^4+16*x^3-58*x^2+93*x-49) ?_
        ring
      _ = 0 := sub_eq_zero.mpr h
  simp only [mul_eq_zero,sub_eq_zero] at e
  simp only [squares,Finset.mem_insert,Finset.mem_singleton]
  rw [or_assoc,or_assoc,or_assoc] at e
  exact e

theorem fifth_choice (r : F) (hr : r^2 = 1) : ∃ t, r = direction t := by
  have h : r^2 = (1:F)^2 := hr.trans (one_pow _).symm
  rcases opposite_or_equal h with e|e
  · exact ⟨false,e⟩
  · exact ⟨true,e⟩

theorem anchored (z : F) {l : F} (hl : l ≠ 0)
    {M : Keys} (hm : M.card = 5) {b d : F} (h : Quintic M 0 0 b (6*0*b) d) :
    ∃ t, arcs z l M = arcs z (direction t) squares := by
  obtain ⟨hb,_,hd⟩ := pure hm h
  have he : l^10 = 1 := by
    apply mul_right_cancel₀ hl
    rw [one_mul,← pow_succ]
    exact (show ∀ x : F, x^11 = x by decide) l
  have hv : (-d*l^5)^2 = 1 := by
    rw [mul_pow,neg_sq,← pow_mul,hd,one_mul]
    exact he
  obtain ⟨t,ht⟩ := fifth_choice _ hv
  have hdir : (direction t)^5 = direction t := by cases t <;> decide
  refine ⟨t,Finset.eq_of_subset_of_card_le ?_ (by rw [Residues.five,arc_card z hl,hm])⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  have hx' : x^5 = -d := by rw [h x hx,hb]; ring
  have hr := Residues.direction_ne t
  refine Finset.mem_image.mpr ⟨x*l/direction t,fifth_in ?_,?_⟩
  · rw [div_pow,mul_pow,hx',ht,hdir,div_self hr]
  · rw [div_mul_cancel₀ _ hr]

end Tied

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
