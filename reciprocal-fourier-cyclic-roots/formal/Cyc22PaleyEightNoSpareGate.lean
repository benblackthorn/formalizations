module

public import Cyc22PaleyEightNoSpareRankCap
import Mathlib.Data.Finset.Card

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

/-- The only possible shapes of a full ten-column extension.
The cases retain the actual row overlap restriction at 4+4. -/
theorem ten_shapes (p : (U,V) ∈ positiveSites q 8 9) (h : V ⊆ W)
    (w : On q U W A B) (nw : W.card = 10) :
    (majority U = 7 ∧ (majority W = 5 ∨ majority W = 6) ∧ doubles W = 0) ∨
    (majority U = 6 ∧ majority W = 5 ∧ doubles W ≤ 1) ∨
    (majority U = 4 ∧ doubles U = 0 ∧ majority W = 7 ∧ doubles W ≤ 3) := by
  have u := (sizes p).1
  have a := split_numbers U
  have b := split_numbers W
  have k := extension_edges p h w
  omega

/-- In these two strata exactness of both signed zero sets follows
from positivity alone, independently of an identity for totals. -/
theorem automatic (p : (U,V) ∈ positiveSites q 8 9)
    (s : majority U = 5 ∨ (majority U = 4 ∧ doubles U = 1)) :
    (U,V) ∈ positiveSites q 8 9 \ deleted ∧
      ∀ G H, On q U V G H → allRows U G H ∧ Sharp q V G H := by
  have x : (U,V) ∉ deleted := by
    intro d
    obtain ⟨_,L,a,r⟩ := (deleted_iff q).mp d
    have e : L.card = 10 := (mem_shape.mp (Finset.mem_filter.mp r).1).2
    obtain ⟨G,H,v⟩ := positive_solution r
    have k := ten_shapes p a v e
    omega
  have z := Finset.mem_sdiff.mpr ⟨p,x⟩
  exact ⟨z,fun _ _ v => ⟨all_rows_live z v,(any_solution p v).mp x⟩⟩

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
