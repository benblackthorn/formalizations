module

public import Cyc22PaleyEightNoSpareDropOdd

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

/-- Nonvanishing of each signal on its prescribed row keys. -/
abbrev allRows (U : Shore) (A B : Signal) :=
  (∀ i ∈ keys U 0, A i ≠ 0) ∧ (∀ i ∈ keys U 1, B i ≠ 0)

/-- Every physical coefficient at every selected row, in either
parity, is nonzero on a residual pair. No equality between the two
coefficients at the same key is asserted. -/
theorem all_rows_live (h : (U,V) ∈ positiveSites q 8 9 \ deleted)
    (w : On q U V A B) : allRows U A B := by
  obtain ⟨p,d⟩ := Finset.mem_sdiff.mp h
  constructor
  · intro i hi hz
    obtain ⟨L,hl,hp,_⟩ := drop_even p w hi hz
    exact d (reinsert p hl hp)
  intro i hi hz
  obtain ⟨L,hl,hp,_⟩ := drop_odd p w hi hz
  exact d (reinsert p hl hp)

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
