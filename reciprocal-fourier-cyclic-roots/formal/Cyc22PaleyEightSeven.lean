module

public import Cyc22PaleyEightShape
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {U V : Shore} {A B : Signal}

theorem seven_of_eight (hu : U.card = 8) (hv : V.card = 10)
    (ha : majority U = 7) (hd : majority V ≤ 6) (hr : doubles V = 0)
    (v : ChannelsAt q (keys U 0) (keys U 1) (keys V 0) (keys V 1) A B)
    (hn : NoEightParent q U V) : False := by
  have ht := key_total U
  have hm := key_majority U
  obtain ⟨h₀,h₁,_⟩ := split_numbers V
  by_cases h : (keys U 0).card = 7
  · obtain ⟨y,hy⟩ := Finset.card_eq_one.mp
      (show (keys U 1).card = 1 by omega)
    rw [hy] at v
    by_cases he : majority V = 6
    · exact unequal_keys hv he hr h v
    · obtain ⟨k,b⟩ := one_hole (V := V) (by omega) (by omega) hr
      exact no_spike_even hn b (by omega) (hy.symm ▸ Finset.mem_singleton_self y) v
  · have h' : (keys U 1).card = 7 := by omega
    obtain ⟨y,hy⟩ := Finset.card_eq_one.mp
      (show (keys U 0).card = 1 by omega)
    rw [hy] at v
    by_cases he : majority V = 6
    · exact unequal_keys hv he hr h' v.swap
    · obtain ⟨k,b⟩ := one_hole (V := V) (by omega) (by omega) hr
      exact no_spike_odd hn b (by omega) (hy.symm ▸ Finset.mem_singleton_self y) v.swap

/-- Both missing-argument and sign obstructions have been used at
this point. There is no remaining one-minority case. -/
theorem eight_without_parent (hp : (U,V) ∈ positiveSites q 8 10)
    (hn : NoEightParent q U V) :
    U.card = 8 ∧ V.card = 10 ∧
    (∃ L R, ChannelsAt q (keys U 0) (keys U 1) (keys V 0) (keys V 1) L R) ∧
    ((majority U = 6 ∧ majority V = 5 ∧ doubles V ≤ 1) ∨
    (majority U = 4 ∧ majority V = 7 ∧ doubles U = 0)) := by
  obtain ⟨hu,hv,hk,h⟩ := eight_shape hp
  obtain ⟨L,R,v⟩ := physical_channels hk
  refine ⟨hu,hv,⟨L,R,v⟩,?_⟩
  rcases h with ⟨ha,hd,hr⟩|h
  · exact (seven_of_eight hu hv ha hd hr v hn).elim
  · exact h

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
