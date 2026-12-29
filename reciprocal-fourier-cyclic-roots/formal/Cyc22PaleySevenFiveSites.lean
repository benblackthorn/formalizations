module

public import Cyc22PaleySevenFiveLine

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

variable {q : C22ProjectiveRoot} {g z l h : F} {R : Keys}

/-- Only the seven positions needed by the two consecutive
recurrences. The remaining site is kept for the converse. -/
structure Fixed (L : Line q g R) : Prop where
  pos2 : L.high 2 + L.low 2 = 0
  neg3 : L.high 3 - L.low 3 = 0
  neg4 : L.high 4 - L.low 4 = 0
  pos5 : L.high 5 + L.low 5 = 0
  neg6 : L.high 6 - L.low 6 = 0
  pos7 : L.high 7 + L.low 7 = 0
  pos8 : L.high 8 + L.low 8 = 0

theorem fixed_sites {L : Line q g R}
    (w : Tracks L z l (red false z l) (blue false z l)) : Fixed L := by
  constructor
  · exact w.plus _ (by simp [red])
  · exact w.minus _ (by simp [blue,red,sub_eq_add_neg])
  · exact w.minus _ (by simp [blue,red,sub_eq_add_neg])
  · exact w.plus _ (by simp [red])
  · apply w.minus
    rw [show (6:F) = -5 by decide]
    simp [blue,red]
  · apply w.plus
    rw [show (7:F) = -4 by decide]
    simp [red,sub_eq_add_neg]
  apply w.plus
  rw [show (8:F) = -3 by decide]
  simp [red,sub_eq_add_neg]

/-- Actual shared coordinate h and the six distinct single sites.
Neither unknown site 0 nor 4 is set to zero without evidence. -/
structure Shared (L : Line q g R) (h : F) : Prop where
  high : L.high h = 0
  low : L.low h = 0
  west3 : L.high (-3) + L.low (-3) = 0
  west2 : L.high (-2) - L.low (-2) = 0
  west1 : L.high (-1) - L.low (-1) = 0
  east1 : L.high 1 + L.low 1 = 0
  east2 : L.high 2 + L.low 2 = 0
  east3 : L.high 3 - L.low 3 = 0

theorem shared_sites {L : Line q g R}
    (w : Tracks L z l (tag z l h) (tag z (-l) (-h))) : Shared L h := by
  have he := split_zero (w.plus h (Finset.mem_insert_self _ _))
    (w.minus h (by rw [tag,neg_mul_neg]; exact Finset.mem_insert_self _ _))
  refine ⟨he.1,he.2,?_,?_,?_,?_,?_,?_⟩
  · exact w.plus _ (by simp [tag,branch,sub_eq_add_neg])
  · exact w.minus _ (by simp [tag,branch])
  · exact w.minus _ (by simp [tag,branch])
  · exact w.plus _ (by simp [tag,branch])
  · exact w.plus _ (by simp [tag,branch])
  exact w.minus _ (by simp [tag,branch,sub_eq_add_neg])

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
