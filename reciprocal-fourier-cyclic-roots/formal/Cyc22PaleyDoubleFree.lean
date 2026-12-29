module

public import Cyc22PaleyDoublePulse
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

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {y w h k : F} {A B : Signal}

theorem two_free_values (b : TwoHoles C D h k)
    (v : ChannelsAt q X Y C D A B) {x : F} (hx : x ∉ X) :
    (∑ i ∈ C, probe q B h x i) - (∑ i ∈ D, probe q B h x i) =
      ft q A h + ft q A k * capWave q ((h-k)*x) := by
  have hc : (∑ i ∈ C, probe q A h x i) = -(∑ i ∈ C, probe q B h x i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have he := v.plus i hi
    rw [ft_add,Pi.add_apply] at he
    rw [probe,probe,eq_neg_of_add_eq_zero_left he,neg_mul]
  have hd : (∑ i ∈ D, probe q A h x i) = ∑ i ∈ D, probe q B h x i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have he := v.minus i hi
    rw [ft_sub,Pi.sub_apply] at he
    rw [probe,probe,sub_eq_zero.mp he]
  have ho : probe q A h x h = ft q A h := by
    rw [probe,sub_self,zero_mul,capWave_zero,mul_one]
  have hk : k ∈ Finset.univ.erase h :=
    Finset.mem_erase.mpr ⟨b.distinct.symm,Finset.mem_univ _⟩
  have hz := probe_zero q v.left h hx
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h),← Finset.add_sum_erase _ _ hk,
    ← b.missing,Finset.sum_union b.apart,ho,hc,hd] at hz
  rw [eq_neg_of_add_eq_zero_left hz]
  rw [show ft q A k * capWave q ((h-k)*x) = probe q A h x k from rfl]
  ring

theorem shared_pair_free (hn : y ≠ w) (b : TwoHoles C D h k)
    (v : ChannelsAt q X {y,w} C D A B) {x : F} (hx : x ∉ X) :
    B y * capWave q (h*y) * signedWave q (recentre h C) (recentre h D) (y-x) +
    B w * capWave q (h*w) * signedWave q (recentre h C) (recentre h D) (w-x) =
      ft q A h + ft q A k * capWave q ((h-k)*x) := by
  have he := two_free_values b v hx
  simp only [pair_probe q hn v.right,Finset.sum_add_distrib] at he
  rw [add_sub_add_comm,one_term,one_term] at he
  exact he

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
