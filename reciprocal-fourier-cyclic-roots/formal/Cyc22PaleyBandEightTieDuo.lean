module

public import Cyc22PaleyBandEightTieDichotomy
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

/-- The missing positive and missing negative members, in that order.
They are relative to the sign centre; neither is the centre itself. -/
structure Opposed (u v : F) : Prop where
  pos : u ≠ 0
  opp : v^5 = -(u^5)

/-- Three hole residues consisting of zero and two specified keys. -/
@[expose] def holes (u v : F) : Keys := {0,u,v}

variable {u v : F}

namespace Opposed

theorem neg (d : Opposed u v) : v ≠ 0 := by
  intro hz
  apply neg_ne_zero.mpr (pow_ne_zero 5 d.pos)
  rw [← d.opp,hz,zero_pow (by decide : 5 ≠ 0)]

theorem ne (d : Opposed u v) : u ≠ v := by
  intro he
  exact (sign_ne (fifth_sign _ d.pos)).2 ((congrArg (fun x : F => x^5) he).trans d.opp)

theorem hole_size (d : Opposed u v) : (holes u v).card = 3 :=
  Finset.card_eq_three.mpr ⟨0,u,v,d.pos.symm,d.neg.symm,d.ne,rfl⟩

theorem hole_sum (d : Opposed u v) : ∑ t ∈ holes u v, t = u+v := by
  rw [holes,Finset.sum_insert (by simp [d.pos.symm,d.neg.symm] : 0 ∉ ({u,v} : Keys)),
    Finset.sum_insert (by simp [d.ne] : u ∉ ({v} : Keys)),Finset.sum_singleton,zero_add]

theorem separate (d : Opposed u v) : Disjoint (holes u v) (removeFifth v) := by
  apply Finset.disjoint_left.mpr
  intro t ht hn
  simp only [holes,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact gap_live d.neg hn
  · exact (sign_ne (fifth_sign _ d.pos)).2 ((gap_mem.mp hn).1.trans d.opp)
  · exact (gap_mem.mp hn).2 rfl

theorem cover (d : Opposed u v) : (holes u v ∪ removeFifth v)ᶜ = removeFifth u := by
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    simp only [Finset.mem_compl,Finset.mem_union,holes,Finset.mem_insert,
      Finset.mem_singleton,not_or] at ht
    refine gap_mem.mpr ⟨?_,ht.1.2.1⟩
    have hp : t ∈ layer5 (u^5) ∪ layer5 (-(u^5)) := by
      rw [partition5 (fifth_sign _ d.pos),Finset.mem_erase]
      exact ⟨ht.1.1,Finset.mem_univ _⟩
    rcases Finset.mem_union.mp hp with h|h
    · exact mem_layer5.mp h
    · exact (ht.2 (gap_mem.mpr ⟨(mem_layer5.mp h).trans d.opp.symm,ht.1.2.2⟩)).elim
  · rw [gap_card d.pos,key_compl,Finset.card_union_of_disjoint d.separate,
      d.hole_size,gap_card d.neg]

end Opposed

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
