module

public import Cyc22PaleyEightNoSpareEveryRow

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

/-- Positive first size with maximum different from six after a deletion. -/
abbrev pivotLayer (a b : ℕ) := 0 < a ∧ max (a-1) b ≠ 6

/-- Choose the slot without inspecting amplitudes. In a 7+1 pair,
drop the singleton. In a 6+2 pair, drop a majority slot. In a 5+3
or 4+4 pair either parity is allowed. -/
theorem pivot_exists (p : (U,V) ∈ positiveSites q 8 9) :
    (∃ i ∈ keys U 0, ∀ A B, On q U V A B → A i ≠ 0) ∨
    (∃ i ∈ keys U 1, ∀ A B, On q U V A B → B i ≠ 0) := by
  have n := key_total U
  have h := (sizes p).1
  have k : pivotLayer (keys U 0).card (keys U 1).card ∨
      pivotLayer (keys U 1).card (keys U 0).card := by
    unfold pivotLayer
    omega
  rcases k with t | t
  · obtain ⟨i,hi⟩ := Finset.card_pos.mp t.1
    refine Or.inl ⟨i,hi,?_⟩
    intro A B w hz
    obtain ⟨L,_,hp,e⟩ := drop_even p w hi hz
    exact t.2 (e.symm.trans (child_sizes hp).1)
  obtain ⟨i,hi⟩ := Finset.card_pos.mp t.1
  refine Or.inr ⟨i,hi,?_⟩
  intro A B w hz
  obtain ⟨L,_,hp,e⟩ := drop_odd p w hi hz
  exact t.2 ((max_comm _ _).trans (e.symm.trans (child_sizes hp).1))

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
