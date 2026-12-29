module

import Cyc22EraseSquareRoom
public import Cyc22EraseSplitShape
public import Cyc22EraseLiveCRT
public import Mathlib.Data.Finset.Card

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
open scoped BigOperators Classical
open Cyc22.LengthInterface.Boundary
open Split (layer smallBit width)

variable {A V : Finset G}

theorem key_card (p : K11 ≃ K11) (P Q : Finset K11)
    (h : ∀ x, x ∈ P ↔ p x ∈ Q) : P.card = Q.card := by
  refine Finset.card_bij (fun x _ => p x) (fun x hx => (h x).mp hx)
    (fun _ _ _ _ e => p.injective e) ?_
  intro y hy
  obtain ⟨x,rfl⟩ := p.surjective y
  exact ⟨x,(h x).mpr hy,rfl⟩

theorem short_card (S : Finset G) {a : Gate.Step} {p : K11 ≃ K11}
    (L : SplitAction (smallBit S) a p) :
    (layer (pullMask a S) true).card = width S :=
  key_card p (layer (pullMask a S) true) (layer S (smallBit S)) (layer_pull L S true)

/-- Odd and paired column keys both equal to zero and one as a set. -/
@[expose] def Columns (C : Finset G) : Prop :=
  layer C true = {0,1} ∧ Split.paired C = {0,1}

/-- Absence of paired keys both in the rows and their complement. -/
@[expose] def EmptyRows (R : Finset G) : Prop :=
  Split.paired R = ∅ ∧ Split.paired Rᶜ = ∅

/-- Unique paired row key zero and unique absent key one. -/
@[expose] def PivotRows (R : Finset G) : Prop :=
  Split.paired R = {0} ∧ Split.paired Rᶜ = {1}

theorem columns (short : width V = 2) (rep : (Split.paired V).card = 2) :
    ∃ b : Gate.Step, Columns (pullMask b V) := by
  have sub : Split.paired V ⊆ layer V (smallBit V) := by
    intro k hk
    rw [Split.paired, Split.vacant, Finset.mem_inter] at hk
    cases smallBit V
    · exact hk.1
    · exact hk.2
  have equal := Finset.eq_of_subset_of_card_le sub (le_of_eq (short.trans rep.symm))
  obtain ⟨u,v,ne,pair⟩ := Finset.card_eq_two.mp rep
  obtain ⟨b,p,h₀,h₁,L⟩ := lift_slots (smallBit V) u v ne
  have exact_pair (x : K11) : p x ∈ Split.paired V ↔ x ∈ ({0,1} : Finset K11) := by
    erw [pair, ← h₀, ← h₁]
    change p x ∈ ({p 0,p 1} : Finset K11) ↔ _
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact or_congr p.injective.eq_iff p.injective.eq_iff
  refine ⟨b, ?_, ?_⟩
  · ext x
    erw [layer_pull L V true]
    change p x ∈ layer V (smallBit V) ↔ _
    rw [← equal]
    exact exact_pair x
  · ext x
    exact (pair_pull L V x).trans (exact_pair x)

theorem no_repeats (ca : A.card = 11) (zero : (Split.paired A).card = 0) :
    ∃ a : Gate.Step, (layer (pullMask a A) true).card = width A ∧
      EmptyRows (pullMask a A) := by
  obtain ⟨a,p,_,_,L⟩ := lift_slots (smallBit A) 0 1 (by decide)
  have e := Finset.card_eq_zero.mp zero
  have f := Finset.card_eq_zero.mp ((size_eleven ca).2.1.trans zero)
  refine ⟨a, short_card A L, ?_, ?_⟩
  · ext x
    erw [pair_pull L, e]
    simp
    exact Finset.notMem_empty _
  · ext x
    erw [gap_pull L, f]
    simp
    exact Finset.notMem_empty _

theorem pivot (ca : A.card = 11) (one : (Split.paired A).card = 1) :
    ∃ a : Gate.Step, (layer (pullMask a A) true).card = width A ∧
      PivotRows (pullMask a A) := by
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp one
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp ((size_eleven ca).2.1.trans one)
  have ne : u ≠ v := by
    intro e
    have h : u ∈ Split.paired A := by rw [hu, Finset.mem_singleton]
    have k : u ∈ Split.paired Aᶜ := by rw [hv, Finset.mem_singleton]; exact e
    rw [Split.paired, Split.vacant, Finset.mem_inter] at h k
    exact (Finset.mem_compl.mp ((Split.in_layer _ _ _).mp k.1))
      ((Split.in_layer _ _ _).mp h.1)
  obtain ⟨a,p,h₀,h₁,L⟩ := lift_slots (smallBit A) u v ne
  refine ⟨a, short_card A L, ?_, ?_⟩
  · ext x
    erw [pair_pull L, hu, ← h₀, Finset.mem_singleton, Finset.mem_singleton]
    exact p.injective.eq_iff
  · ext x
    erw [gap_pull L, hv, ← h₁, Finset.mem_singleton, Finset.mem_singleton]
    exact p.injective.eq_iff

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
end
