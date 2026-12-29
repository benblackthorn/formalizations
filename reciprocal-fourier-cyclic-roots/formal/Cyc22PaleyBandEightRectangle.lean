module

import Mathlib.Data.Finset.Card
public import Cyc22PaleyBandEightLoss

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open BandSeven (base)

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence renaming Below → Face

/-- Fit condition together with strictly positive loss. -/
@[expose] def Active (q : C22ProjectiveRoot) (p : Masks) : Prop :=
  Fits p ∧ 0 < loss q (sites p)

variable {q : C22ProjectiveRoot} {p T : Masks} {a b m n : ℕ}

theorem membership : p ∈ positiveSites q m n ↔
    (p.1.card = m ∧ p.2.card = n) ∧ Active q p := by
  rw [show (p ∈ positiveSites q m n) ↔ p ∈ shape m n ∧ Active q p from
    Finset.mem_filter, mem_shape]

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
