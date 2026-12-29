module

public import Cyc22PaleyReverseWords
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

theorem reverse_three {S : Keys} (hs : S.card = 3) :
    ∃ h k r : F, h ≠ k ∧ h ≠ r ∧ k ≠ r ∧ S = {h,k,r} := by
  obtain ⟨h,hh⟩ := Finset.card_pos.mp (show 0 < S.card by rw [hs]; decide)
  have he : (S.erase h).card = 2 := by rw [Finset.card_erase_of_mem hh,hs]
  obtain ⟨k,r,hkr,ht⟩ := Finset.card_eq_two.mp he
  have hn : h ∉ ({k,r} : Keys) := by rw [← ht]; exact Finset.notMem_erase _ _
  refine ⟨h,k,r,?_,?_,hkr,?_⟩
  · intro h₁
    exact hn (Finset.mem_insert.mpr (.inl h₁))
  · intro h₂
    exact hn (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr h₂)))
  rw [← ht,Finset.insert_erase hh]

/-- Three distinct nonzero directions for the reverse equations. -/
structure ReverseAxes (a b c : F) : Prop where
  nz₁ : a ≠ 0
  nz₂ : b ≠ 0
  nz₃ : c ≠ 0
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

theorem reverse_axes {p t u w : F} {C : Keys}
    (e : (Cᶜ).erase p = {t,u,w}) (htu : t ≠ u) (htw : t ≠ w) (huw : u ≠ w) :
    ReverseAxes (t-p) (t-u) (t-w) := by
  have hn : p ∉ ({t,u,w} : Keys) := by rw [← e]; exact Finset.notMem_erase _ _
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
  have hi : Function.Injective (fun i : F => t-i) := by
    intro i j h
    simpa only [sub_sub_cancel] using congrArg (fun x => t-x) h
  refine ⟨sub_ne_zero.mpr (Ne.symm hn.1),sub_ne_zero.mpr htu,sub_ne_zero.mpr htw,?_,?_,?_⟩
  · exact fun h => hn.2.1 (hi h)
  · exact fun h => hn.2.2 (hi h)
  · exact fun h => huw (hi h)

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
