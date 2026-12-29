module

public import Cyc22PaleyEightNoSpareDisjoint

import Mathlib.Data.Finset.Lattice.Lemmas

public section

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

variable {q : C22ProjectiveRoot} {U V : Shore} {A B : Signal}

/-- Seven sites in one column layer force both smaller-layer
keys to be doubled. Each row coefficient is nonzero at its own
physical index. This applies before subtracting deletions. -/
theorem seven_columns (p : (U,V) ∈ positiveSites q 8 9) (hc : majority V = 7)
    (w : On q U V A B) :
    doubles U = 0 ∧ doubles V = 2 ∧
    (((keys V 0).card = 7 ∧ keys V 1 ⊆ keys V 0) ∨
      ((keys V 1).card = 7 ∧ keys V 0 ⊆ keys V 1)) ∧
    (∀ t ∈ keys U 0, A t ≠ 0) ∧ (∀ t ∈ keys U 1, B t ≠ 0) := by
  obtain ⟨hu,hv⟩ := sizes p
  have ht := key_total V
  have hm := key_majority V
  have e := (edge_bounds p).2.2
  have hd : doubles U = 0 := by omega
  have hr : (keys U 0 ∪ keys U 1).card = 8 := by
    have := key_sizes U
    omega
  have hxy : Disjoint (keys U 0) (keys U 1) :=
    Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.card_eq_zero.mp ((key_inter U).trans hd))
  refine ⟨hd,?_⟩
  by_cases h : (keys V 0).card = 7
  · obtain ⟨hs,he,ho⟩ := full_seven w hxy hr h
    refine ⟨?_,Or.inl ⟨h,hs⟩,he,ho⟩
    rw [← key_inter,Finset.inter_eq_right.mpr hs]
    omega
  have hk : (keys V 1).card = 7 := by omega
  have w' : ChannelsAt q (keys U 0) (keys U 1) (keys V 1) (keys V 0) A (-B) := by
    refine ⟨w.left,?_,?_,?_,?_⟩
    · intro i hi
      exact w.right i (by simpa using hi)
    · simpa only [← sub_eq_add_neg] using w.minus
    · simpa only [sub_neg_eq_add] using w.plus
    exact fun t => w.nontrivial ⟨t.1,neg_eq_zero.mp t.2⟩
  obtain ⟨hs,he,ho⟩ := full_seven w' hxy hr hk
  refine ⟨?_,Or.inr ⟨hk,hs⟩,he,?_⟩
  · rw [← key_inter,Finset.inter_eq_left.mpr hs]
    omega
  intro t ht
  simpa using ho t ht

theorem seven_columns_key (p : (U,V) ∈ positiveSites q 8 9) (hc : majority V = 7) :
    doubles U = 0 ∧ doubles V = 2 := by
  obtain ⟨A,B,w⟩ := witness p
  have e := seven_columns p hc w
  exact ⟨e.1,e.2.1⟩

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
