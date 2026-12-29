module

public import Cyc22DigitsLabelCentralFlatQuadSevenBand

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Low

variable {q : C22ProjectiveRoot} {A B : Signal} {T E D J : Keys}

theorem paired_difference (q : C22ProjectiveRoot) (A B : Signal) (r : F) :
    ft q (A+B) r - ft q (A-B) r = 2 * ft q B r := by
  rw [ft_wave,ft_wave,ft_wave,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.add_apply,Pi.sub_apply]
  ring

theorem double_zero (w : ChannelsAt q Tᶜ E Dᶜ J A B) :
    Zeros (J \ D) (ft q B) := by
  intro r hr
  obtain ⟨hj,hd⟩ := Finset.mem_sdiff.mp hr
  have he := paired_difference q A B r
  rw [w.plus r (Finset.mem_compl.mpr hd),w.minus r hj,sub_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by norm_num)

theorem double_signal (ht : T.card = 4) (hd : D.card = 5) (hj : J.card = 5)
    (hr : (J \ D).card = 2) (w : ChannelsAt q Tᶜ E Dᶜ J A B) : B ≠ 0 := by
  intro hb
  have hz : Zeros (Dᶜ ∪ J) (ft q A) := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · simpa [hb] using w.plus v hv
    simpa [hb] using w.minus v hv
  have hc : Tᶜ.card ≤ (Dᶜ ∪ J).card := by
    have he : Dᶜ ∩ J = J \ D := by
      ext v
      simp only [Finset.mem_inter,Finset.mem_compl,Finset.mem_sdiff,and_comm]
    have ec := Finset.card_union_add_card_inter Dᶜ J
    rw [he,hr,Finset.card_compl,ZMod.card,hd,hj] at ec
    rw [Finset.card_compl,ZMod.card,ht]
    omega
  exact w.nontrivial ⟨prime_cut w.left hz hc,hb⟩

theorem double_nonzero (ht : T.card = 4) (he : E.card = 3) (hd : D.card = 5)
    (hj : J.card = 5) (hr : (J \ D).card = 2) (w : ChannelsAt q Tᶜ E Dᶜ J A B)
    {x : F} (hx : x ∈ E) : B x ≠ 0 := by
  intro hx0
  apply double_signal ht hd hj hr w
  refine prime_cut (X:=E.erase x) ?_ (double_zero w)
    (by rw [hr,Finset.card_erase_of_mem hx,he])
  intro v hv
  exact Finset.mem_erase.mpr ⟨fun e => hv (e.symm ▸ hx0),w.right v hv⟩

theorem on_three {x i j : F} (hx : x ∈ E) (hp : E.erase x = {i,j})
    (hi : i ≠ j) (w : ChannelsAt q Tᶜ E Dᶜ J A B)
    {r : F} (hr : r ∈ J \ D) :
    Band q (B x) (B i*capWave q (r*i)+B j*capWave q (r*j)) := by
  have he := double_zero w r hr
  rw [ft_wave] at he
  have hu : (∑ v ∈ E, B v*capWave q (r*v)) = 0 := by
    rw [← he]
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro v _ hv
    rw [show B v = 0 from not_ne_iff.mp fun h => hv (w.right v h),zero_mul]
  rw [← Finset.insert_erase hx,Finset.sum_insert (Finset.notMem_erase _ _),hp,
    Finset.sum_insert (by simpa using hi : i ∉ ({j} : Keys)),Finset.sum_singleton] at hu
  have hc := congrArg (fun z => z - B x*capWave q (r*x)) hu
  simp only [add_sub_cancel_left,zero_sub] at hc
  rw [hc]
  exact ((Band.self q (B x)).scale (Whole.wave _ _)).neg

end Low

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
