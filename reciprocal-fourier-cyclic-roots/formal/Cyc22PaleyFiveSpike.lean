module

public import Cyc22PaleyFiveProbe
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {X C D : Keys} {A B : Signal} {w h : F}

theorem ChannelsAt.five_spike (v : ChannelsAt q X {w} C D A B)
    (hs : max X.card 1 ≤ (C ∪ D).card) (h : F) : fiveAmp q B h w ≠ 0 := by
  refine mul_ne_zero ?_ (capWave_ne q _)
  intro hz
  have hb : B = 0 := by
    funext i
    change B i = 0
    by_contra hn
    exact hn ((Finset.mem_singleton.mp (v.right i hn)).symm ▸ hz)
  have hk : max X.card ({w} : Keys).card ≤ (C ∪ D).card := by
    rw [Finset.card_singleton]
    exact hs
  exact v.nontrivial (zero_if_one_slice v.left v.right v.plus v.minus hk (.inr hb))

theorem ChannelsAt.five_plus (v : ChannelsAt q X {w} C D A B) (t r : F) (hr : r ∈ C) :
    probe q A h t r = -(fiveAmp q B h w) * capWave q ((w-t)*(r-h)) := by
  have he := v.plus r hr
  rw [ft_add,Pi.add_apply] at he
  calc
    _ = -probe q B h t r := by
      rw [probe,probe,eq_neg_of_add_eq_zero_left he,neg_mul]
    _ = _ := by rw [probe_spike q v.right,fiveAmp,mul_comm (r-h),neg_mul]

theorem ChannelsAt.five_minus (v : ChannelsAt q X {w} C D A B) (t r : F) (hr : r ∈ D) :
    probe q A h t r = fiveAmp q B h w * capWave q ((w-t)*(r-h)) := by
  have he := v.minus r hr
  rw [ft_sub,Pi.sub_apply] at he
  calc
    _ = probe q B h t r := by rw [probe,probe,sub_eq_zero.mp he]
    _ = _ := by rw [probe_spike q v.right,fiveAmp,mul_comm (r-h)]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
