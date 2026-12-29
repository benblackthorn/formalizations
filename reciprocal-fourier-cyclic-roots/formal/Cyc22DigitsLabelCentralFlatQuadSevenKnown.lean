module

import Cyc22RestCoordinates
public import Cyc22DigitsLabelCentralFlatQuadSevenDoubles

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.BooleanAlgebra

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble
  renaming two_points → pair_keys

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

variable {q : C22ProjectiveRoot} {A B : Signal} {T E D J : Keys} {x : F}

/-- Two true doubles suffice to place the three minority positions
in the same integral band after clearing a single factor eleven. -/
theorem minority_band (he : E.card = 3) (hr : (J \ D).card = 2)
    (w : ChannelsAt q Tᶜ E Dᶜ J A B) (hx : x ∈ E) (v : F) :
    Band q (B x) (11 * B v) := by
  obtain ⟨i,j,hij,hp⟩ := pair_keys
    (show (E.erase x).card = 2 by rw [Finset.card_erase_of_mem hx,he])
  obtain ⟨r,s,hrm,hsm,hrs⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < (J \ D).card)
  obtain ⟨hi,hj⟩ := two_axes hrs hij (on_three hx hp hij w hrm) (on_three hx hp hij w hsm)
  by_cases hv : v ∈ E
  · by_cases hh : v = x
    · rw [hh]; exact (Band.self q (B x)).eleven
    have hm := Finset.mem_erase.mpr ⟨hh,hv⟩
    rw [hp,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact hi
    exact hj
  have h0 : B v = 0 := not_ne_iff.mp fun hn => hv (w.right v hn)
  rw [h0,mul_zero]
  exact Band.zero _ _

theorem minority_ft (he : E.card = 3) (hr : (J \ D).card = 2)
    (w : ChannelsAt q Tᶜ E Dᶜ J A B) (hx : x ∈ E) (v : F) :
    Band q (B x) (11 * ft q B v) := by
  rw [ft_wave,Finset.mul_sum]
  apply Band.sum
  intro i _
  rw [← mul_assoc]
  exact (minority_band he hr w hx i).scale (Whole.wave _ _)

/-- Outside the two holes, the plus channel is zero or twice the
minority transform. Retain the factor of two on the band generator. -/
theorem off_holes (he : E.card = 3) (hr : (J \ D).card = 2)
    (w : ChannelsAt q Tᶜ E Dᶜ J A B) (hx : x ∈ E) {v : F} (hv : v ∉ D \ J) :
    Band q (2 * B x) (11 * ft q (A+B) v) := by
  by_cases h : v ∈ D
  · have hj : v ∈ J := by
      by_contra hn
      exact hv (Finset.mem_sdiff.mpr ⟨h,hn⟩)
    have hp := paired_difference q A B v
    rw [w.minus v hj,sub_zero] at hp
    rw [hp,mul_left_comm]
    exact (minority_ft he hr w hx v).twice
  rw [w.plus v (Finset.mem_compl.mpr h),mul_zero]
  exact Band.zero _ _

theorem hole_size (hd : D.card = 5) (hj : J.card = 5) (hr : (J \ D).card = 2) :
    (D \ J).card = 2 := by
  have h1 := Finset.card_sdiff_add_card_inter D J
  have h2 := Finset.card_sdiff_add_card_inter J D
  rw [Finset.inter_comm] at h1
  omega

end Low

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
