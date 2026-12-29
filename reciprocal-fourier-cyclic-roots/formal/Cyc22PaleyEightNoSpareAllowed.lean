module

public import Cyc22PaleyEightNoSpareFourParent
public import Cyc22PaleyEightNoSpareParent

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

/-- Necessary condition on the *ten*-column mask only. In particular
it does not assert that an allowed mask has positive loss. -/
abbrev allowed (U W : Shore) :=
  (majority U = 7 ∧ (majority W = 5 ∨ majority W = 6) ∧ doubles W = 0) ∨
  (majority U = 6 ∧ majority W = 5 ∧
    ((doubles U = 1 ∧ doubles W = 0) ∨ (doubles U = 2 ∧ doubles W ≤ 1))) ∨
  (majority U = 4 ∧ doubles U = 0 ∧ majority W = 7 ∧ doubles W = 3)

theorem must_allow (p : (U,V) ∈ positiveSites q 8 9) (h : V ⊆ W)
    (w : On q U W A B) (nw : W.card = 10) : allowed U W := by
  rcases ten_shapes p h w nw with e | ⟨a,b,c⟩ | ⟨a,b,c,_⟩
  · exact Or.inl e
  · refine Or.inr (Or.inl ⟨a,b,?_⟩)
    rcases (six_requires_overlap p a).2.2 with d | d
    · have m := (full_parent p a d h nw w).2.2
      exact Or.inl ⟨d,(key_inter W).symm.trans
        (Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp m))⟩
    exact Or.inr ⟨d,c⟩
  exact Or.inr (Or.inr ⟨a,b,c,(balanced_parent p a h w nw).2.1⟩)

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
