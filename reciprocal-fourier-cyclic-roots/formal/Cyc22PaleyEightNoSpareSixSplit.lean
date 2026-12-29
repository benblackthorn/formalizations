module

public import Cyc22PaleyEightNoSpareOverlap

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

variable {q : C22ProjectiveRoot} {U V : Shore}

theorem overlap_six (p : (U,V) ∈ positiveSites q 8 9) (h : majority U = 6)
    (h₁ : doubles U = 1) :
    Disjoint (keys V 0) (keys V 1) := by
  obtain ⟨hu,hv⟩ := sizes p
  obtain ⟨A,B,w⟩ := witness p
  obtain ⟨_,hd,_⟩ := six_requires_overlap p h
  have u := key_total U
  have a := key_majority U
  have e : (keys U 0 ∩ keys U 1).card = 1 := (key_inter U).trans h₁
  have r : (keys U 0 ∪ keys U 1).card ≤ 8 := by
    have := key_sizes U
    omega
  have v : 8 ≤ (keys V 0 ∪ keys V 1).card := by
    have := key_sizes V
    omega
  by_cases b : (keys U 1).card = 2
  · exact overlap_cost w b e r v
  have k : (keys U 0).card = 2 := by omega
  exact overlap_cost w.swap k (by rw [Finset.inter_comm]; exact e)
    (by rw [Finset.union_comm]; exact r) v

/-- Exhaustive *necessary* strata of a six-plus-two positive pair.
All three occur as alternatives before any parent deletion test;
no assertion of attainment follows from this disjunction. -/
theorem six_split (p : (U,V) ∈ positiveSites q 8 9) (h : majority U = 6) :
    majority V = 5 ∧
      ((doubles U = 1 ∧ doubles V = 0) ∨
       (doubles U = 2 ∧ (doubles V = 0 ∨ doubles V = 1))) := by
  obtain ⟨hm,hb,h₀ | h₀⟩ := six_requires_overlap p h
  · exact ⟨hm,Or.inl ⟨h₀,(key_inter V).symm.trans
      (Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp
        (overlap_six p h h₀)))⟩⟩
  exact ⟨hm,Or.inr ⟨h₀,by omega⟩⟩

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
