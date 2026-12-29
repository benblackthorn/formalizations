module

public import Cyc22PaleySixFibre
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

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {h y : F} {A B : Signal}

theorem signed_probe_eq (ha : Disjoint C D) (hm : C ∪ D = Finset.univ.erase h)
    (v : ChannelsAt q X Y C D A B) {x : F} (hx : x ∉ X) :
    (∑ r ∈ C, probe q B h x r) - (∑ r ∈ D, probe q B h x r) = ft q A h := by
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
  have hz := probe_zero q v.left h hx
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h),← hm,
    Finset.sum_union ha,ho,hc,hd] at hz
  rw [eq_neg_of_add_eq_zero_left hz]
  ring

theorem one_minor_ne (v : ChannelsAt q X {y} C D A B)
    (hs : max X.card ({y} : Keys).card ≤ (C ∪ D).card) : B y ≠ 0 := by
  intro hy
  have hb : B = 0 := by
    funext i
    change B i = 0
    by_contra hn
    have e := Finset.mem_singleton.mp (v.right i hn)
    exact hn (e.symm ▸ hy)
  exact v.nontrivial (zero_if_one_slice v.left v.right v.plus v.minus hs (.inr hb))

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
