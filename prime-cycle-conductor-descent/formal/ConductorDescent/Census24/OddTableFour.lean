module

public import ConductorDescent.Census24.OddTableProposal

/-!
# The templates on four magnitudes
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset
open Packed renaming Group → Template

/-- Oriented template rows on 4 nonzero magnitudes. -/
@[expose]
noncomputable def table4 : List Template :=
  eval% ((delta% tableProposal) 4)

theorem table4_eq : templates 4 = table4 :=
  eq_of_beq (by decide +kernel)

end ConductorDescent.Census24.OddLabels
