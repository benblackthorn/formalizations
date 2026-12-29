module

public import Cyc22PaleyDoubleErase
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {X C D : Keys} {y w r : F} {A B : Signal}

/-- The surviving pulse is nonzero because the one shared frequency
already imposes a relation between its two coefficients. -/
theorem shared_pulse_ne (hn : y ≠ w) (hx : X.card = 6) (b : TwoKeys C D)
    (v : ChannelsAt q X {y,w} C D A B) (hz : ft q B r = 0) : B y ≠ 0 := by
  intro h
  rw [pair_ft q hn v.right,h,zero_mul,zero_add] at hz
  have hw := (mul_eq_zero.mp hz).resolve_right (capWave_ne q _)
  have hb : B = 0 := by
    funext i
    change B i = 0
    by_contra hi
    have he := v.right i hi
    rw [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with he|he
    · exact hi (he.symm ▸ h)
    · exact hi (he.symm ▸ hw)
  have hc : ({y,w} : Keys).card ≤ 2 := Finset.card_le_two
  have hs : max X.card ({y,w} : Keys).card ≤ (C ∪ D).card := by
    rw [hx,b.size]
    omega
  exact v.nontrivial (zero_if_one_slice v.left v.right v.plus v.minus hs (.inr hb))

theorem shared_phase (hn : y ≠ w) (hb : Within {y,w} B) (hz : ft q B r = 0) (h : F) :
    B w * capWave q (h*w) =
      -(B y * capWave q (h*y) * capWave q ((h-r)*(w-y))) := by
  rw [pair_ft q hn hb] at hz
  have he := eq_neg_of_add_eq_zero_right hz
  calc
    _ = B w * capWave q (r*w) * capWave q ((h-r)*w) := by
      rw [mul_assoc,← capWave_add,show r*w+(h-r)*w = h*w by ring]
    _ = _ := by
      rw [he,neg_mul,mul_assoc,mul_assoc,← capWave_add,← capWave_add,
        show r*y+(h-r)*w = h*y+(h-r)*(w-y) by ring]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
