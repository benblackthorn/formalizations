module

public import Cyc22PaleyPhysicalOpposite
public import Cyc22PaleyTripleImpossible
import Mathlib.Data.Finset.Card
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

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal}

/-- Remove only the occurrence of the double in D. The occurrence
in C is kept during normalisation. -/
theorem double_to_nine (hc : C.card = 5) (hd : D.card = 5)
    (hi : (C ∩ D).card = 1) :
    ∃ r : F, r ∈ C ∧ r ∈ D ∧ TwoKeys C (D.erase r) := by
  obtain ⟨r,hr⟩ := Finset.card_eq_one.mp hi
  have he : r ∈ C ∩ D := by rw [hr]; exact Finset.mem_singleton_self r
  obtain ⟨hh,hk⟩ := Finset.mem_inter.mp he
  refine ⟨r,hh,hk,hc,by rw [Finset.card_erase_of_mem hk,hd],?_⟩
  apply Finset.disjoint_left.mpr
  intro i hp hn
  have hm := Finset.mem_inter.mpr ⟨hp,(Finset.mem_erase.mp hn).2⟩
  rw [hr,Finset.mem_singleton] at hm
  exact (Finset.mem_erase.mp hn).1 hm

theorem ChannelsAt.drop_negative (v : ChannelsAt q X Y C D A B) (r : F) :
    ChannelsAt q X Y C (D.erase r) A B :=
  ⟨v.left,v.right,v.plus,fun i hi => v.minus i (Finset.mem_erase.mp hi).2,v.nontrivial⟩

theorem ChannelsAt.double_zero (v : ChannelsAt q X Y C D A B)
    {r : F} (hc : r ∈ C) (hd : r ∈ D) : ft q B r = 0 := by
  have hp := v.plus r hc
  have hm := v.minus r hd
  rw [ft_add,Pi.add_apply] at hp
  rw [ft_sub,Pi.sub_apply,sub_eq_zero] at hm
  rw [hm,← two_mul] at hp
  exact (mul_eq_zero.mp hp).resolve_left (by norm_num : (2 : ℂ) ≠ 0)

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
