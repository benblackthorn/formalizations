module

public import Cyc22PaleyEightNoSpareRepeatMissing

import Mathlib.FieldTheory.Finite.Basic

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SixField
  renaming normD → wing

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace Repeated

open FiveCut FourCut

/-- Major row keys outside the wing. -/
abbrev rest (X : Keys) := X \ wing

variable {q : C22ProjectiveRoot} {X C D : Keys} {A B : Signal}

theorem Fixed.left_four (f : Fixed q X C D A B) : (rest X).card = 4 := by
  have i : (1:F) ∉ ({-1} : Keys) :=
    fun h => (by decide : (1:F) ≠ -1) (Finset.mem_singleton.mp h)
  rw [rest,Finset.card_sdiff_of_subset f.inside,f.x,wing,
    Finset.card_insert_of_notMem i,Finset.card_singleton]

theorem Fixed.total (f : Fixed q X C D A B) {n : ℕ} (v : n < 10) :
    moment (rest X) n + ((1:F)^n + (-1)^n) + moment Xᶜ n = 0 := by
  have d : Disjoint (rest X) wing := by
    apply Finset.disjoint_left.mpr
    intro _ h
    exact (Finset.mem_sdiff.mp h).2
  have a : rest X ∪ wing = X := by
    ext x
    rw [Finset.mem_union,rest,Finset.mem_sdiff]
    refine ⟨fun h => h.elim (fun k => k.1) (fun k => f.inside k),?_⟩
    intro h
    by_cases v : x ∈ wing
    · exact Or.inr v
    exact Or.inl ⟨h,v⟩
  have w : moment wing n = (1:F)^n + (-1)^n := by
    have i : (1:F) ∉ ({-1} : Keys) :=
      fun h => (by decide : (1:F) ≠ -1) (Finset.mem_singleton.mp h)
    rw [moment,SevenField.FiveSide.powers,wing,Finset.sum_insert i,Finset.sum_singleton]
  rw [← w]
  unfold moment SevenField.FiveSide.powers
  rw [← Finset.sum_union d,a,Finset.sum_add_sum_compl]
  exact FiniteField.sum_pow_lt_card_sub_one F n (by rw [ZMod.card]; exact v)

theorem Fixed.retained (f : Fixed q X C D A B) :
    moment (rest X) 1 = 0 ∧ moment (rest X) 2 = 1 ∧ moment (rest X) 3 = 0 := by
  obtain ⟨a,b,c⟩ := f.moments
  have l := f.total (by decide : 1 < 10)
  have m := f.total (by decide : 2 < 10)
  have r := f.total (by decide : 3 < 10)
  rw [a] at l
  rw [b] at m
  rw [c] at r
  exact ⟨by linear_combination l,
    by linear_combination m - (by decide : (11:F) = 0),by linear_combination r⟩

end Repeated

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
