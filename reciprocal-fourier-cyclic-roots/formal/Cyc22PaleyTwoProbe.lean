module

public import Cyc22PaleyTwoHoles
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Erase

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {C D X : Keys} {h k y : F} {A B : Signal}

theorem ChannelsAt.nine_spike (a : TwoKeys C D) (hx : X.card = 6)
    (v : ChannelsAt q X {y} C D A B) : B y ≠ 0 := by
  intro hy
  have hb : B = 0 := by
    funext i
    change B i = 0
    by_contra hn
    have e := Finset.mem_singleton.mp (v.right i hn)
    exact hn (e.symm ▸ hy)
  have hs : max X.card ({y} : Keys).card ≤ (C ∪ D).card := by
    rw [a.size,hx,Finset.card_singleton]
    decide
  exact v.nontrivial (zero_if_one_slice v.left v.right v.plus v.minus hs (.inr hb))

theorem two_probe (b : TwoHoles C D h k)
    (v : ChannelsAt q X {y} C D A B) {x : F} (hx : x ∉ X) :
    B y * capWave q (h*y) * signedWave q (recentre h C) (recentre h D) (y-x) =
    ft q A h + ft q A k * capWave q ((h-k)*x) := by
  have hc : (∑ r ∈ C, probe q A h x r) = -(∑ r ∈ C, probe q B h x r) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have he := v.plus r hr
    rw [ft_add,Pi.add_apply] at he
    rw [probe,probe,eq_neg_of_add_eq_zero_left he,neg_mul]
  have hd : (∑ r ∈ D, probe q A h x r) = ∑ r ∈ D, probe q B h x r := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have he := v.minus r hr
    rw [ft_sub,Pi.sub_apply] at he
    rw [probe,probe,sub_eq_zero.mp he]
  have ho : probe q A h x h = ft q A h := by
    rw [probe,sub_self,zero_mul,capWave_zero,mul_one]
  have hk : k ∈ Finset.univ.erase h :=
    Finset.mem_erase.mpr ⟨b.distinct.symm,Finset.mem_univ _⟩
  have hz := probe_zero q v.left h hx
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h),← Finset.add_sum_erase _ _ hk,
    ← b.missing,Finset.sum_union b.apart,ho,hc,hd] at hz
  rw [signedWave,← probe_spectrum q v.right,eq_neg_of_add_eq_zero_left hz]
  rw [show ft q A k * capWave q ((h-k)*x) = probe q A h x k from rfl]
  ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
