module

public import Cyc22DigitsLabelCentralFlatQuadSevenHoles

import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Low

/-- On an overlap the original uncovered row returns an impossible
odd integral price. All transforms use the same projective root. -/
theorem scarce (q : C22ProjectiveRoot) : Scarce q := by
  intro T E D J ht he hd hj hr hn hg A B w
  obtain ⟨x,hx,htx⟩ : ∃ x, x ∈ E ∧ x ∈ T := by
    by_contra h
    apply hn
    exact Finset.disjoint_left.mpr fun x hx hxt => h ⟨x,hx,hxt⟩
  have hA : A x = 0 := not_ne_iff.mp fun h => Finset.mem_compl.mp (w.left x h) htx
  have hb : B x ≠ 0 := double_nonzero ht he hd hj hr w hx
  apply Band.impossible (q:=q) hb
  have hh : Band q (2 * B x)
      (∑ r : F, ((11*11) * ft q (A+B) r) * capWave q ((-x)*r)) := by
    apply Band.sum
    intro r _
    rw [mul_assoc (11:ℂ) 11]
    exact (all_bands he hd hj hr hg w hx r).scale (Whole.wave _ _)
  rw [synthesis_at,Pi.add_apply,hA,zero_add,
    show (11:ℂ)*11*(11*B x)=11^3*B x by ring] at hh
  exact hh

variable {q : C22ProjectiveRoot} {Y T D J : Keys} {A B : Signal}

/-- Row support follows from the three low-jet inputs alone. -/
theorem rows (jet : Jets q) : Rows q :=
  rows_of_scarce jet (scarce q)

/-- Complete directional support separation conditional on the jet law. -/
theorem visibility (jet : Jets q) : Visibility q :=
  visibility_of_scarce jet (scarce q)

/-- A selected reserve cannot be the unique extra zero. -/
theorem not_marked (jet : Jets q) (row : Rows q)
    (f : Frame Y T D J) (w : ChannelsAt q Tᶜ Y Dᶜ J A B)
    (hk : special D J ∈ J) : channelBin q A B ≠ (0,1) := by
  rw [bin_read jet row f w]
  rcases minus_read jet.leading f w with full | ⟨hh,_⟩
  · rw [full,Finset.card_compl,ZMod.card,f.j]
    decide
  exact (hh hk).elim

end Low

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
