module

import Cyc22BandEightConstantRowsShore
import Cyc22SixColumnSign
public import Cyc22PaleyBandSixUpperRules
import Mathlib.Data.Finset.Card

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

namespace Return

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns
  renaming choice → opposite_or_equal

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
  renaming different → nonopposite

variable {M : Keys} {a c : F}

theorem compare_squares (h : Quartic M 0 a 0 c) {x y : F}
    (hx : x ∈ M) (hy : y ∈ M) (hn : x^2 ≠ y^2) : x^2 + y^2 + a = 0 := by
  have e : (x^2-y^2)*(x^2+y^2+a) = 0 := by
    calc
      _ = x^4-y^4+a*(x^2-y^2) := by ring
      _ = 0 := by rw [h x hx,h y hy]; ring
  exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hn)

theorem two_radii (hm : M.card = 4) (h : Quartic M 0 a 0 c) :
    ∃ x y : F, x ≠ 0 ∧ y ≠ 0 ∧ ∀ t ∈ M, (t = x ∨ t = -x) ∨ t = y ∨ t = -y := by
  obtain ⟨x,hx,hx₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({0} : Keys).card < M.card by rw [hm,Finset.card_singleton]; decide)
  have ex : x ≠ 0 := fun he => hx₀ (Finset.mem_singleton.mpr he)
  have hs : ({0,x,-x} : Keys).card = 3 :=
    Finset.card_eq_three.mpr ⟨_,_,_,Ne.symm ex,Ne.symm (neg_ne_zero.mpr ex),nonopposite ex,rfl⟩
  obtain ⟨y,hy,hy₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({0,x,-x} : Keys).card < M.card by rw [hs,hm]; decide)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hy₀
  have he : y^2 ≠ x^2 := fun h' => hy₀ (.inr (opposite_or_equal h'))
  refine ⟨x,y,ex,fun e => hy₀ (.inl e),?_⟩
  intro t ht
  by_cases et : t^2 = x^2
  · exact .inl (opposite_or_equal et)
  right
  apply opposite_or_equal
  exact add_right_cancel (add_right_cancel
    ((compare_squares h ht hx et).trans (compare_squares h hy hx he).symm))

end Return

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
