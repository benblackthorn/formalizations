module

public import Cyc22DigitsLabelCentralFlatMomentPair
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.ZMod.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Charge-one pair at residues four and eight. -/
abbrev charge1 : Keys := {4,8}
/-- Charge-two pair at residues two and ten. -/
abbrev charge2 : Keys := {2,10}
/-- Charge-six pair at residues three and nine. -/
abbrev charge6 : Keys := {3,9}
/-- Charge-eight singleton at residue six. -/
abbrev charge8 : Keys := {6}
/-- Charge-nine pair at residues five and seven. -/
abbrev charge9 : Keys := {5,7}

/-- Union of the five charge blocks. -/
abbrev bands (A B D E G : Keys) := A ∪ B ∪ D ∪ E ∪ G

/-- Membership constraints for the five subsets of charge classes. -/
structure Blocks (A B D E G : Keys) : Prop where
  one : A ⊆ charge1
  two : B ⊆ charge2
  six : D ⊆ charge6
  eight : E ⊆ charge8
  nine : G ⊆ charge9

theorem nine_digits : bands charge1 charge2 charge6 charge8 charge9 = ({0,1} : Keys)ᶜ := by
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    simp only [bands,charge1,charge2,charge6,charge8,charge9,Finset.mem_union,
      Finset.mem_insert,Finset.mem_singleton] at hi
    rw [Finset.mem_compl]
    rcases hi with ((((h|h)|(h|h))|(h|h))|h)|(h|h) <;> subst i <;> decide
  · rw [Finset.card_compl,ZMod.card,Finset.card_pair zero_ne_one]
    decide

theorem carve {C : Keys} (h : InBand 1 0 C) :
    ∃ A B D E G, Blocks A B D E G ∧ C = bands A B D E G := by
  refine ⟨C ∩ charge1,C ∩ charge2,C ∩ charge6,C ∩ charge8,C ∩ charge9,
    ⟨Finset.inter_subset_right,Finset.inter_subset_right,Finset.inter_subset_right,
      Finset.inter_subset_right,Finset.inter_subset_right⟩,?_⟩
  have hs : C ⊆ ({0,1} : Keys)ᶜ := by
    intro i hi
    apply Finset.mem_compl.mpr
    intro hj
    rcases Finset.mem_insert.mp hj with h₀|h₁
    · exact h.vn (h₀ ▸ hi)
    · exact h.un (Finset.mem_singleton.mp h₁ ▸ hi)
  rw [← nine_digits] at hs
  calc
    C = C ∩ bands charge1 charge2 charge6 charge8 charge9 :=
      (Finset.inter_eq_left.mpr hs).symm
    _ = _ := by
      ext i
      simp only [bands,Finset.mem_inter,Finset.mem_union,and_or_left]

variable {A B D E G : Keys}

theorem Blocks.separate (h : Blocks A B D E G) :
    Disjoint A B ∧ Disjoint (A ∪ B) D ∧ Disjoint (A ∪ B ∪ D) E ∧
    Disjoint (A ∪ B ∪ D ∪ E) G := by
  have hab := Finset.union_subset_union h.one h.two
  have hd := Finset.union_subset_union hab h.six
  have he := Finset.union_subset_union hd h.eight
  have d₁ : Disjoint charge1 charge2 := Finset.disjoint_iff_inter_eq_empty.mpr (by decide)
  have d₂ : Disjoint (charge1 ∪ charge2) charge6 :=
    Finset.disjoint_iff_inter_eq_empty.mpr (by decide)
  have d₃ : Disjoint (charge1 ∪ charge2 ∪ charge6) charge8 :=
    Finset.disjoint_iff_inter_eq_empty.mpr (by decide)
  have d₄ : Disjoint (charge1 ∪ charge2 ∪ charge6 ∪ charge8) charge9 :=
    Finset.disjoint_iff_inter_eq_empty.mpr (by decide)
  exact ⟨d₁.mono h.one h.two,d₂.mono hab h.six,d₃.mono hd h.eight,d₄.mono he h.nine⟩

theorem Blocks.size (h : Blocks A B D E G) :
    (bands A B D E G).card = A.card+B.card+D.card+E.card+G.card := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.separate
  rw [bands,Finset.card_union_of_disjoint h₄,Finset.card_union_of_disjoint h₃,
    Finset.card_union_of_disjoint h₂,Finset.card_union_of_disjoint h₁]

theorem Blocks.bounds (h : Blocks A B D E G) :
    A.card ≤ 2 ∧ B.card ≤ 2 ∧ D.card ≤ 2 ∧ E.card ≤ 1 ∧ G.card ≤ 2 :=
  ⟨(Finset.card_le_card h.one).trans (by decide),(Finset.card_le_card h.two).trans (by decide),
    (Finset.card_le_card h.six).trans (by decide),(Finset.card_le_card h.eight).trans (by decide),
    (Finset.card_le_card h.nine).trans (by decide)⟩

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
