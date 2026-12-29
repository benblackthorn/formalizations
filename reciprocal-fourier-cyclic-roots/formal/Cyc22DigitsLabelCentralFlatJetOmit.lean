module

public import Cyc22DigitsLabelCentralFlatJetBorder
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Weighted row pairing of the two wave families with the second triple negated. -/
abbrev mixed (q : C22ProjectiveRoot) (N : Keys) (y t : Labels) :=
  rowMix (dye N) (wave q y) (wave q (-t))

variable {q : C22ProjectiveRoot} {y t : Labels} {A B : Signal} {N : Keys} {u v : F}

theorem mixed_act (q : C22ProjectiveRoot) (N : Keys) (t : Labels) (i : Fin 3)
    (hy : Clean y) (hb : Within (Sites y) B) :
    act (mixed q N y t i) (weightsAt B y) = synth q (tint N (ft q B)) (t i) := by
  simp only [act,mixed,rowMix,blend,Finset.sum_mul,← Finset.sum_add_distrib,synth]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← dye_tint,← triple_ft q hy hb,act]
  have he : wave q (-t) a i = capWave q (-(a*t i)) := by
    rw [wave,Pi.neg_apply,mul_neg]
  rw [he]
  ring

theorem minus_wave (q : C22ProjectiveRoot) (v : F) (t : Labels) (i : Fin 3) :
    wave q (-t) v i = capWave q (-(v*t i)) := by
  rw [wave,Pi.neg_apply,mul_neg]

theorem omitted (ht : Within (Sites t)ᶜ A) (hb : Within (Sites y) B) (hy : Clean y)
    {τ : ℂ} (h : ∀ a, ft q A a = (if a = v then τ else 0) - tint N (ft q B) a)
    (i : Fin 3) :
    act (mixed q N y t i) (weightsAt B y) = wave q (-t) v i * τ := by
  have hz : A (t i) = 0 := by
    by_contra hn
    exact Finset.mem_compl.mp (ht _ hn) (in_sites t i)
  have hs := synth_ft q A (t i)
  rw [hz,mul_zero,synth] at hs
  simp only [h,sub_mul,Finset.sum_sub_distrib] at hs
  have ha := (sub_eq_zero.mp hs).symm
  rw [mixed_act q N t i hy hb,synth,ha,minus_wave]
  rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
  · rw [ite_eq_left rfl,mul_comm]
  · intro a _ hn
    rw [ite_eq_right hn,zero_mul]

theorem whole_transform (w : ChannelsAt q (Sites t)ᶜ (Sites y) Nᶜ N A B) (a : F) :
    ft q A a = (if a = 0 then 0 else 0) - tint N (ft q B) a := by
  rw [ite_self,zero_sub,tint]
  by_cases hn : a ∈ N
  · have h := w.minus a hn
    rw [ft_sub,Pi.sub_apply] at h
    rw [ite_eq_left hn,neg_neg]
    exact sub_eq_zero.mp h
  · have h := w.plus a (Finset.mem_compl.mpr hn)
    rw [ft_add,Pi.add_apply] at h
    rw [ite_eq_right hn]
    exact eq_neg_of_add_eq_zero_left h

theorem border_transform (w : ChannelsAt q (Sites t)ᶜ (Sites y) (bright v N) (dark u N) A B)
    (a : F) :
    ft q A a = (if a = v then ft q A v + tint N (ft q B) v else 0) - tint N (ft q B) a := by
  by_cases he : a = v
  · rw [he,ite_eq_left rfl,add_sub_cancel_right]
  rw [ite_eq_right he,zero_sub,tint]
  by_cases hn : a ∈ N
  · have h := w.minus a (Finset.mem_insert.mpr (.inr hn))
    rw [ft_sub,Pi.sub_apply] at h
    rw [ite_eq_left hn,neg_neg]
    exact sub_eq_zero.mp h
  · have h := w.plus a (Finset.mem_compl.mpr fun e =>
      hn ((Finset.mem_insert.mp e).resolve_left he))
    rw [ft_add,Pi.add_apply] at h
    rw [ite_eq_right hn]
    exact eq_neg_of_add_eq_zero_left h

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
