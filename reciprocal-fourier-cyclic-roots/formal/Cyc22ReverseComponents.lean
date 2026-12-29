module

public import Cyc22ReverseBudget

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse

open scoped Classical

/-- The original reverse field, with all three pending proofs visible. -/
theorem reverse_of_components (q : C22ProjectiveRoot)
    (no_overlap : ∀ {U V : Shore},
      (U,V) ∈ ((other q).filter fun p => ¬ 6 < majority p.1) → doubles U ≠ 1)
    (eight : (((other q).filter fun p => ¬ 6 < majority p.1).filter
      fun p => Paley.paleyRows p.1 ∧ majority p.2 = 8).card = 24200)
    (seven : (((other q).filter fun p => ¬ 6 < majority p.1).filter
      fun p => Paley.paleyRows p.1 ∧ majority p.2 = 7).card = 48400) :
    ((other q).filter fun p => ¬ 6 < majority p.1).card = 36300 + 48400 := by
  rw [reverse_budget q no_overlap,eight,seven]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse
