module

import Cyc22SixSingleCircle
public import Cyc22DigitsLabelCentralFlatMarks
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle
  renaming wave_separates → wave_inj

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Difference of two unit waves based at the same frequency. -/
abbrev pulseAt (q : C22ProjectiveRoot) (u y z : F) : Signal := twin q u y z 1 (-1)

variable {q : C22ProjectiveRoot} {X N : Keys} {A B : Signal} {u v y z : F}

theorem pulse_zero (q : C22ProjectiveRoot) (u : F) (hyz : y ≠ z) (r : F) :
    pulseAt q u y z r = 0 ↔ r = u := by
  rw [pulseAt,twin,mul_one,mul_neg_one,← sub_eq_add_neg,sub_eq_zero]
  constructor
  · intro e
    by_contra he
    exact hyz (mul_left_cancel₀ (sub_ne_zero.mpr he) (wave_inj q e))
  · intro e
    rw [e,sub_self,zero_mul,zero_mul]

/-- Channel conditions for a row pair and the bright and dark column sets. -/
abbrev MarkedChannels (q : C22ProjectiveRoot) (X N : Keys) (u v y z : F) (A B : Signal) :=
  ChannelsAt q X {y,z} (bright v N) (dark u N) A B

theorem both_centre (m : Marks u v N) (w : MarkedChannels q X N u v y z A B) :
    ft q A u = 0 ∧ ft q B u = 0 := by
  have hi : u ∈ bright v N ∩ dark u N := by rw [mark_inter m]; exact Finset.mem_singleton_self _
  have hp := w.plus u (Finset.mem_inter.mp hi).1
  have hn := w.minus u (Finset.mem_inter.mp hi).2
  rw [ft_add,Pi.add_apply] at hp
  rw [ft_sub,Pi.sub_apply,sub_eq_zero] at hn
  rw [hn,← two_mul] at hp
  have he := (mul_eq_zero.mp hp).resolve_left two_ne_zero
  exact ⟨hn.trans he,he⟩

theorem marked_two (w : MarkedChannels q X N u v y z A B) (hyz : y ≠ z) (r : F) :
    ft q B r = twin q u y z (B y*capWave q (u*y)) (B z*capWave q (u*z)) r := by
  have he (t : F) : B t * capWave q (r*t) =
      capWave q ((r-u)*t) * (B t * capWave q (u*t)) := by
    rw [mul_left_comm,← capWave_add,show (r-u)*t+u*t = r*t by ring]
  rw [ft_wave]
  calc
    _ = ∑ i ∈ ({y,z} : Keys), B i * capWave q (r*i) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hn => ?_
      have hz : B i = 0 := not_ne_iff.mp fun hh => hn (w.right i hh)
      rw [hz,zero_mul]
    _ = _ := by rw [Finset.sum_pair hyz,he y,he z,twin]

theorem marked_pulse (m : Marks u v N) (w : MarkedChannels q X N u v y z A B)
    (hyz : y ≠ z) (hx : X.card ≤ 10) :
    ∃ b : ℂ, b ≠ 0 ∧ ∀ r, ft q B r = b * pulseAt q u y z r := by
  have h := (both_centre m w).2
  rw [marked_two w hyz,twin_centre] at h
  have hk := eq_neg_of_add_eq_zero_right h
  refine ⟨B y * capWave q (u*y),?_,?_⟩
  · intro e
    have he : B = 0 := by
      funext i
      change B i = 0
      by_contra hn
      rcases Finset.mem_insert.mp (w.right i hn) with h₁|h₁
      · rw [h₁] at hn
        exact mul_ne_zero hn (capWave_ne _ _) e
      · rw [Finset.mem_singleton.mp h₁] at hn
        rw [e,neg_zero] at hk
        exact mul_ne_zero hn (capWave_ne _ _) hk
    have hs : max X.card ({y,z} : Keys).card ≤ (bright v N ∪ dark u N).card := by
      rw [mark_cover m,Finset.card_pair hyz]
      omega
    exact w.nontrivial (zero_if_one_slice w.left w.right w.plus w.minus hs (.inr he))
  · intro r
    rw [marked_two w hyz,hk,pulseAt,twin,twin]
    ring

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
