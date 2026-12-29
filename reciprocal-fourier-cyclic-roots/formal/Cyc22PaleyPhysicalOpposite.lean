module

public import Cyc22PaleyReadOpposite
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

/-- The masks in the conclusion are exactly those in the relation.
Neither row orientation is discarded and the column order is unchanged. -/
theorem forced_opposite_pair (hu : U.card = 8) (hv : V.card = 10)
    (ha : majority U = 6) (hd : majority V = 5) (hr : doubles V = 0)
    (v : ChannelsAt q (keys U 0) (keys U 1) (keys V 0) (keys V 1) A B)
    (hn : NoEightParent q U V) : (U,V) ∈ oppositeCell := by
  have ht := key_total U
  have hm := key_majority U
  have hs := (split_numbers V).1
  obtain ⟨h,s⟩ := one_hole hd (by omega) hr
  by_cases he : (keys U 0).card = 6
  · have h₂ : (keys U 1).card = 2 := by omega
    obtain ⟨y,w,hw,hk⟩ := Finset.card_eq_two.mp h₂
    rw [hk] at v
    have hl := (read_opposite hw he s v (fun z hz hz' =>
      no_spike_even hn s (by omega) (hk.symm ▸ hz) hz')).1
    rw [← hk,pack_keys,pack_keys] at hl
    exact hl
  · have ho : (keys U 1).card = 6 := by omega
    have h₂ : (keys U 0).card = 2 := by omega
    obtain ⟨y,w,hw,hk⟩ := Finset.card_eq_two.mp h₂
    rw [hk] at v
    have hl := (read_opposite hw ho s v.swap (fun z hz hz' =>
      no_spike_odd hn s (by omega) (hk.symm ▸ hz) hz')).2
    rw [← hk,pack_keys,pack_keys] at hl
    exact hl

theorem eight_residual (hp : (U,V) ∈ positiveSites q 8 10) (hn : NoEightParent q U V)
    (he : (U,V) ∉ oppositeCell) :
    U.card = 8 ∧ V.card = 10 ∧
    (∃ L R, ChannelsAt q (keys U 0) (keys U 1) (keys V 0) (keys V 1) L R) ∧
    ((majority U = 6 ∧ majority V = 5 ∧ doubles V = 1) ∨
      (majority U = 4 ∧ majority V = 7 ∧ doubles U = 0)) := by
  obtain ⟨hu,hv,⟨L,R,v⟩,h⟩ := eight_without_parent hp hn
  refine ⟨hu,hv,⟨L,R,v⟩,?_⟩
  rcases h with ⟨ha,hd,hr⟩|h
  · by_cases h₀ : doubles V = 0
    · exact (he (forced_opposite_pair hu hv ha hd h₀ v hn)).elim
    · exact .inl ⟨ha,hd,by omega⟩
  · exact .inr h

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
