module

public import Cyc22PaleySixFieldCoordinates
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

/-- Fibre of the three-root cubic at the specified value. -/
@[expose] def cubicRow (t c : F) : Keys := Finset.univ.filter fun x => cubic t x = c

/-- Fibre of the cubic times the linear factor for the fourth site. -/
@[expose] def quarticRow (t v c : F) : Keys :=
  Finset.univ.filter fun x => (x-v)*cubic t x = c

theorem scalar_cubic_two : ∀ c : F, c ≠ 0 → (cubicRow 2 c).card < 3 := by decide

theorem scalar_cubic_three : ∀ c : F, c ≠ 0 → 3 ≤ (cubicRow 3 c).card →
    c = 3 ∧ cubicRow 3 c = Y 0 9 := by decide

/-- Eleven shifts and eleven values; at most eleven scalar evaluations
per cell. The equalities retain the actual ordered residue labels. -/
theorem scalar_quartic_two : ∀ v c : F, c ≠ 0 → 4 ≤ (quarticRow 2 v c).card →
    v = 1 ∧ c = 6 ∧ quarticRow 2 v c = outer 1 1 := by decide

theorem scalar_quartic_three : ∀ v c : F, c ≠ 0 → (quarticRow 3 v c).card < 4 := by
  decide

theorem scalar_targets :
    tri 2 = inner 1 1 ∧ tri 3 = X 0 9 ∧ (outer 1 1).card = 4 ∧ (Y 0 9).card = 3 := by
  decide

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
