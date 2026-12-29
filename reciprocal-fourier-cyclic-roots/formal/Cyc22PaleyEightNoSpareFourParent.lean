module

public import Cyc22PaleyEightNoSpareCuts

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

variable {q : C22ProjectiveRoot} {U V W : Shore} {A B : Signal}

theorem balanced_parent (p : (U,V) ∈ positiveSites q 8 9)
    (ha : majority U = 4) (h : V ⊆ W)
    (w : On q U W A B) (nw : W.card = 10) :
    doubles U = 0 ∧ doubles W = 3 ∧
    (((keys W 0).card = 7 ∧ keys W 1 ⊆ keys W 0) ∨
      ((keys W 1).card = 7 ∧ keys W 0 ⊆ keys W 1)) := by
  have k := ten_shapes p h w nw
  have e : doubles U = 0 := by omega
  have g : majority W = 7 := by omega
  have x := (sizes p).1
  have f := key_total W
  have a := key_majority W
  have y := key_sizes U
  have s : Disjoint (keys U 0) (keys U 1) :=
    Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.card_eq_zero.mp ((key_inter U).trans e))
  have r : (keys U 0 ∪ keys U 1).card = 8 := by omega
  refine ⟨e,?_⟩
  by_cases t : (keys W 0).card = 7
  · have v := (full_seven w s r t).1
    refine ⟨?_,Or.inl ⟨t,v⟩⟩
    rw [← key_inter,Finset.inter_eq_right.mpr v]
    omega
  have u : (keys W 1).card = 7 := by omega
  have z : ChannelsAt q (keys U 0) (keys U 1) (keys W 1) (keys W 0) A (-B) := by
    refine ⟨w.left,?_,?_,?_,?_⟩
    · intro i hi
      exact w.right i (by simpa using hi)
    · simpa only [← sub_eq_add_neg] using w.minus
    · simpa only [sub_neg_eq_add] using w.plus
    exact fun m => w.nontrivial ⟨m.1,neg_eq_zero.mp m.2⟩
  have v := (full_seven z s r u).1
  refine ⟨?_,Or.inr ⟨u,v⟩⟩
  rw [← key_inter,Finset.inter_eq_left.mpr v]
  omega

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
