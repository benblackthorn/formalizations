module

public import Cyc22PaleyBandSixCubicSynthesis
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Cubic

/-- Three-element set with sum equal to three times the chosen mean. -/
abbrev tripleAt (k : F) (S : Keys) : Prop :=
  S.card = 3 ∧ ∑ v ∈ S, v = 3*k

variable {P N : Keys} {k : F}

theorem shared (hp : tripleAt k P) (hn : tripleAt k N) (hd : P ≠ N) :
    (P ∩ N).card ≤ 1 := by
  by_contra h
  obtain ⟨ha,hb⟩ := hp
  obtain ⟨hc,hd'⟩ := hn
  have hs : ¬ P ⊆ N := fun he =>
    hd (Finset.eq_of_subset_of_card_le he (by omega))
  have e : (P \ N).card ≠ 0 := by
    intro he
    exact hs (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp he))
  have f := Finset.card_sdiff (t := P) (s := N)
  rw [Finset.inter_comm N P] at f
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (by omega : (P \ N).card = 1)
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_sdiff]; omega : (N \ P).card = 1)
  have eq : (∑ i ∈ P \ N, i) = ∑ i ∈ N \ P, i :=
    (Finset.sum_sdiff_eq_sum_sdiff_iff (f := fun i : F => i)).mpr (hb.trans hd'.symm)
  rw [hx,hy,Finset.sum_singleton,Finset.sum_singleton] at eq
  subst y
  have he : x ∈ P \ N := by rw [hx]; exact Finset.mem_singleton_self _
  have ht : x ∈ N \ P := by rw [hy]; exact Finset.mem_singleton_self _
  exact (Finset.mem_sdiff.mp he).2 (Finset.mem_sdiff.mp ht).1

theorem read (h : tripleAt k P) :
    ∃ x y z : F, x+y+z = 0 ∧ P = {k+x,k+y,k+z} := by
  obtain ⟨hc,hs⟩ := h
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hc
  have e : a ∉ ({b,c} : Keys) := by simp [hab,hac]
  have f : b ∉ ({c} : Keys) := fun h => hbc (Finset.mem_singleton.mp h)
  rw [Finset.sum_insert e,Finset.sum_insert f,Finset.sum_singleton] at hs
  refine ⟨a-k,b-k,c-k,?_,?_⟩
  · change a+(b+c) = 3*k at hs
    calc
      a-k+(b-k)+(c-k) = (a+(b+c))-3*k := by ring
      _ = 0 := by rw [hs,sub_self]
  · rw [show k+(a-k) = a by ring,show k+(b-k) = b by ring,show k+(c-k) = c by ring]

end Cubic

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
