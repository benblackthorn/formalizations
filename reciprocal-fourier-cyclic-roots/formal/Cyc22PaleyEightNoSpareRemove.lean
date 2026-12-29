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

variable {q : C22ProjectiveRoot} {U V W : Shore}

/-- Remove any of the ten physical columns without changing the
rows. Fitting follows from the rank edges, not merely from the
old ten-column fit. -/
theorem remove_column (p : (U,W) ∈ positiveSites q 8 10)
    (h : V ⊆ W) (hv : V.card = 9) : (U,V) ∈ positiveSites q 8 9 := by
  obtain ⟨hu,hw⟩ := mem_shape.mp (Finset.mem_filter.mp p).1
  change U.card = 8 at hu
  change W.card = 10 at hw
  obtain ⟨hf,hl⟩ := (Finset.mem_filter.mp p).2
  change Fits (U,W) at hf
  change 0 < loss q (sites (U,W)) at hl
  obtain ⟨_,a,b⟩ := positive_bounds (by omega : U.card ≤ W.card) hf hl
  simp only [loss_sites] at hl
  change (0:ℤ) < (U.card : ℤ) - ((c22OrderedFourierMinor q U W).rank : ℤ) at hl
  obtain ⟨m,d⟩ := row_sub h
  have fit : Fits (U,V) := by
    change majority U + doubles V ≤ V.card ∧ doubles U + majority V ≤ V.card
    omega
  obtain ⟨A,B,v⟩ := positive_solution p
  rw [positiveSites]
  exact Finset.mem_filter.mpr ⟨mem_shape.mpr ⟨hu,hv⟩,fit,
    positive_of_channels (q := q) (U := U) (V := V) (A := A) (B := B) (restrict h v)⟩

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
