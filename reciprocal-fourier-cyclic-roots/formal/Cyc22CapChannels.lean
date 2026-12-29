module

public import Cyc22CapHole
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

attribute [local instance] primeFact

/-- Nontrivial supported signals with prescribed zeros of the sum and difference transforms. -/
structure ChannelsAt (q : C22ProjectiveRoot) (X Y C D : Keys) (A B : Signal) : Prop where
  left : Within X A
  right : Within Y B
  plus : Zeros C (ft q (A+B))
  minus : Zeros D (ft q (A-B))
  nontrivial : ¬ (A=0 ∧ B=0)

variable {q : C22ProjectiveRoot} {C D X Y : Keys} {A B : Signal} {h y : F}

theorem ChannelsAt.swap (v : ChannelsAt q X Y C D A B) :
    ChannelsAt q Y X C D B A := by
  refine ⟨v.right,v.left,?_,?_,fun t => v.nontrivial ⟨t.2,t.1⟩⟩
  · rw [add_comm B A]
    exact v.plus
  · intro r hr
    have he := v.minus r hr
    rw [ft_sub,Pi.sub_apply] at he ⊢
    exact sub_eq_zero.mpr (sub_eq_zero.mp he).symm

theorem ChannelsAt.spike (b : OneHole C D h) (hc : X.card = 7)
    (v : ChannelsAt q X {y} C D A B) : B y ≠ 0 := by
  intro hy
  have hb : B = 0 := by
    funext i
    change B i = 0
    by_contra hn
    have e := Finset.mem_singleton.mp (v.right i hn)
    exact hn (e.symm ▸ hy)
  have hsize : max X.card ({y} : Keys).card ≤ (C ∪ D).card := by
    rw [b.cover,hc,Finset.card_singleton]
    decide
  exact v.nontrivial (zero_if_one_slice v.left v.right v.plus v.minus hsize (.inr hb))

theorem ChannelsAt.hole_value (b : OneHole C D h)
    (v : ChannelsAt q X {y} C D A B) {x : F} (hx : x ∉ X) :
    B y * capWave q (h*y) *
      spectrum (c22ActualCRTPrimeRoot q) (recentre h C) (recentre h D) (y-x) = ft q A h := by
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
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h),← b.all_but,
    Finset.sum_union b.separate,ho,hc,hd] at hz
  rw [← probe_spectrum q v.right,eq_neg_of_add_eq_zero_left hz]
  ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
