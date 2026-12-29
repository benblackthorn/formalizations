module

import Cyc22SixPowerOrient
public import Cyc22DigitsLabelCentralFlatSolder
import Mathlib.Data.Finset.Card

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixPower
  renaming exchange_columns → flip_columns

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open C22Digits.Center (Sides)
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {U V : Shore} {X Y C D : Keys} {A B : Signal}

theorem solder_trace (w : ChannelsAt q (keys U 0) (keys U 1) (keys V 0) (keys V 1) A B) :
    TraceWord q U V A B := by
  obtain ⟨h₀,h₁⟩ := solder_keys A B
  obtain ⟨k₀,k₁⟩ := solder_spectrum q A B
  refine ⟨solder A B,⟨?_,?_,?_⟩,live_word ⟨h₀,h₁⟩,live_word ⟨k₀,k₁⟩⟩
  · intro h
    apply w.nontrivial
    rw [h] at h₀ h₁
    exact ⟨h₀.symm,h₁.symm⟩
  · intro i hi
    have hs := site_key i
    rcases parity_cases (c22ActualSiteParity i) with hp|hp
    · rw [hp] at hs
      rw [solder,ite_eq_left hp] at hi
      rw [← hs]
      exact mem_keys.mp (w.left _ hi)
    · rw [hp] at hs
      rw [solder,hp,ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] at hi
      rw [← hs]
      exact mem_keys.mp (w.right _ hi)
  · intro j hj
    have hs := site_key j
    rcases parity_cases (c22ActualSiteParity j) with hp|hp
    · rw [hp] at hs
      have hm : c22ActualSiteResidue j ∈ keys V 0 := mem_keys.mpr (by rw [hs]; exact hj)
      exact (congrArg (c22ActualPositiveTransform q (solder A B)) hs).symm.trans
        ((congrFun k₀ _).trans (w.plus _ hm))
    · rw [hp] at hs
      have hm : c22ActualSiteResidue j ∈ keys V 1 := mem_keys.mpr (by rw [hs]; exact hj)
      exact (congrArg (c22ActualPositiveTransform q (solder A B)) hs).symm.trans
        ((congrFun k₁ _).trans (w.minus _ hm))

theorem trace_rows (hu : Sides U X Y) (w : ChannelsAt q X Y (keys V 0) (keys V 1) A B) :
    TraceWord q U V A B := by
  rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact solder_trace w
  · obtain ⟨v,hv,hr,hc⟩ := solder_trace w.swap
    have he : ft q (B-A) = -(ft q (A-B)) := by rw [ft_sub,ft_sub,neg_sub]
    rw [add_comm B A,he,live_neg] at hc
    exact ⟨v,hv,hr.trans (add_comm _ _),hc⟩

/-- Odd majority row: swap the two actual words. Odd majority
column: negate the second word before any row swap. Neither
operation replaces q or assumes an unlabelled rank invariant. -/
theorem trace_channels (hu : Sides U X Y) (hv : Sides V C D) (w : ChannelsAt q X Y C D A B) :
    TraceWord q U V A B := by
  rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact trace_rows hu w
  · obtain ⟨v,hv,hr,hc⟩ := trace_rows hu (flip_columns w)
    rw [live_neg] at hr
    rw [← sub_eq_add_neg,sub_neg_eq_add] at hc
    exact ⟨v,hv,hr,hc.trans (add_comm _ _)⟩

theorem recover_channels (hu : Sides U X Y) (hv : Sides V C D)
    (h : (c22OrderedFourierMinor q U V).rank < U.card) :
    ∃ A B, ChannelsAt q X Y C D A B := by
  obtain ⟨A,B,w⟩ := physical_channels h
  suffices ∃ A B, ChannelsAt q X Y (keys V 0) (keys V 1) A B by
    obtain ⟨A',B',v⟩ := this
    rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨A',B',v⟩
    · exact ⟨A',-B',flip_columns v⟩
  rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨A,B,w⟩
  · exact ⟨B,A,w.swap⟩

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
