module

public import Cyc22PaleySevenRigid
public import Cyc22PaleySevenRemaining
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField

/-- Three distinct possible omissions with every other residue covered. -/
structure Gaps (C D : Keys) (h a b : F) : Prop where
  left : h ≠ a
  right : h ≠ b
  sep : a ≠ b
  outside : ∀ r, r ∉ ({h,a,b} : Keys) → r ∈ C ∪ D

theorem recover_gaps {C D : Keys} {h : F} {c : Bool}
    (hp : C ⊆ unshift h (colour c)) (hn : D ⊆ unshift h (colour (!c)))
    (hs : C.card + D.card = 8) : (C ∪ D).card = 8 ∧ ∃ a b, Gaps C D h a b := by
  have hg := colour_hole h c
  have ht : Disjoint C D :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ => Finset.disjoint_left.mp hg.separate (hp h₁) (hn h₂)
  have hu : (C ∪ D).card = 8 := (Finset.card_union_of_disjoint ht).trans hs
  have hv : h ∈ (C ∪ D)ᶜ := by
    apply Finset.mem_compl.mpr
    intro h'
    have hh : h ∈ unshift h (colour c) ∪ unshift h (colour (!c)) := by
      rcases Finset.mem_union.mp h' with e|e
      · exact Finset.mem_union.mpr (.inl (hp e))
      · exact Finset.mem_union.mpr (.inr (hn e))
    rw [hg.all_but] at hh
    exact Finset.notMem_erase _ _ hh
  have he : (((C ∪ D)ᶜ).erase h).card = 2 := by
    rw [Finset.card_erase_of_mem hv,key_compl,hu]
  obtain ⟨a,b,hab,e⟩ := Finset.card_eq_two.mp he
  have h₀ := Finset.notMem_erase h ((C ∪ D)ᶜ)
  rw [e] at h₀
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h₀
  refine ⟨hu,a,b,h₀.1,h₀.2,hab,?_⟩
  intro r hr
  by_contra hw
  have hm := Finset.mem_compl.mpr hw
  rw [← Finset.insert_erase hv,e] at hm
  exact hr hm

end SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
