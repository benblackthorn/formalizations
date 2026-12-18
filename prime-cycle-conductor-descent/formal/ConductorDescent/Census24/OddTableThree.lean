module

public import ConductorDescent.Census24.OddTableProposal

/-!
# The templates on three magnitudes
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset
open Packed renaming Group → Template

/-- Oriented template rows on 3 nonzero magnitudes. -/
@[expose]
noncomputable def table3 : List Template :=
  eval% ((delta% tableProposal) 3)

theorem table3_eq : templates 3 = table3 :=
  eq_of_beq (by decide +kernel)

end ConductorDescent.Census24.OddLabels
