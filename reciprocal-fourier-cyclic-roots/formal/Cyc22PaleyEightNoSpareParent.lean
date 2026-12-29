module

public import Cyc22PaleyEightNoSpareSingle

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

variable {q : C22ProjectiveRoot} {U V W : Shore} {A B : Signal}

/-- A true parent of a surviving one-overlap row has five columns
of each parity, with no common key. This conclusion uses the same
nonzero supported solution on the extension. -/
theorem full_parent (p : (U,V) ∈ positiveSites q 8 9) (hm : majority U = 6)
    (ho : doubles U = 1) (h : V ⊆ W) (hw : W.card = 10) (w : On q U W A B) :
    (keys W 0).card = 5 ∧ (keys W 1).card = 5 ∧ Disjoint (keys W 0) (keys W 1) := by
  obtain ⟨hu,hv⟩ := sizes p
  have hv₀ : doubles V = 0 := (key_inter V).symm.trans
    (Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp (overlap_six p hm ho)))
  obtain ⟨hb,hc⟩ := increase h (by omega)
  have h₅ := (six_split p hm).1
  have fit : Fits (U,W) := by
    change majority U + doubles W ≤ W.card ∧ doubles U + majority W ≤ W.card
    omega
  have loss₀ := positive_of_channels (q := q) (U := U) (V := W) (A := A) (B := B) w
  have j := (positive_bounds (by omega : U.card ≤ W.card) fit loss₀).1
  simp only [loss_sites] at loss₀
  change (0:ℤ) < (U.card : ℤ) - ((c22OrderedFourierMinor q U W).rank : ℤ) at loss₀
  have x := (split_numbers U).1
  have y := (split_numbers W).1
  have u := key_total W
  have a := key_majority W
  refine ⟨by omega,by omega,?_⟩
  have s := key_total U
  have b := key_majority U
  have e := (key_inter U).trans ho
  have d : (keys U 0 ∪ keys U 1).card ≤ 8 := by
    have := key_sizes U
    omega
  have t : 8 ≤ (keys W 0 ∪ keys W 1).card := by
    have := key_sizes W
    omega
  by_cases z : (keys U 1).card = 2
  · exact overlap_cost w z e d t
  exact overlap_cost w.swap (by omega)
    (by rw [Finset.inter_comm]; exact e) (by rw [Finset.union_comm]; exact d) t

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
