module

public import Cyc22ReverseOverlapChannels

/-! The centered frame retains both copies of zero and all four free majority frequencies. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

/-- R and S retain zero; C and D need not be disjoint, nor need D avoid the free set Cᶜ. -/
structure Chart (R S C D : Keys) : Prop where
  five : R.card = 5
  four : S.card = 4
  common : R ∩ S = {0}
  seven : C.card = 7
  three : D.card = 3
  centered : ∑ e ∈ Cᶜ, e = 0

variable {U V : Shore} {R S C D : Keys} {y : F}

theorem Original.chart (o : Original U V R S C D y) :
    Chart (moved y R) (moved y S) (moved (centre C) C) (moved (centre C) D) := by
  refine ⟨(moved_size _ _).trans o.five, (moved_size _ _).trans o.four, ?_,
    (moved_size _ _).trans o.seven, (moved_size _ _).trans o.three, moved_mean o.seven⟩
  ext x
  rw [Finset.mem_inter, translated, translated, ← Finset.mem_inter, o.shared,
    Finset.mem_singleton, Finset.mem_singleton]
  exact ⟨fun e => add_right_cancel (e.trans (zero_add y).symm),
    fun e => by rw [e, zero_add]⟩

theorem Chart.both (c : Chart R S C D) : 0 ∈ R ∧ 0 ∈ S := by
  rw [← Finset.mem_inter, c.common]
  exact Finset.mem_singleton_self _

theorem Chart.holes (c : Chart R S C D) : ((R ∪ S)ᶜ).card = 3 := by
  have h := Finset.card_union_add_card_inter R S
  rw [c.common, Finset.card_singleton, c.five, c.four] at h
  rw [Finset.card_compl, ZMod.card]
  omega

theorem Chart.free (c : Chart R S C D) : (Cᶜ).card = 4 := by
  rw [Finset.card_compl, ZMod.card, c.seven]

theorem Chart.short_only (c : Chart R S C D) : (S.erase 0).card = 3 := by
  rw [Finset.card_erase_of_mem c.both.2, c.four]

theorem Chart.long_only (c : Chart R S C D) : (R.erase 0).card = 4 := by
  rw [Finset.card_erase_of_mem c.both.1, c.five]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
