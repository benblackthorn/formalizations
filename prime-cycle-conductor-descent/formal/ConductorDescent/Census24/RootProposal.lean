module

public import ConductorDescent.Census24.Directory
public import ConductorDescent.Census24.Proposal

/-!
# The two copies of the first menu

Generate an address order from the recorded keys on one side
and their complements on the other.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

/-- Sort both copies of the checked first menu. -/
@[expose]
def initialProposal (combine : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Report)
    (ps : List Page) : Report := Id.run do
  let mod := 2^120-1
  let mut goal := 0
  for t in [:24] do
    for d in [:5] do
      let c := if t == 0 then (if d == 0 then 48 else 0) else (if d == 0 then 8 else 10)
      goal := goal + (c <<< (8*((5*(24-t)+3*d)%15)))
  let mut entries := #[]
  for (count,chunks) in ps do
    let mut code := 0
    for x in chunks.reverse do code := x + (code <<< 4096)
    for j in [:count] do
      entries := entries.push ((code >>> (180*j+60)) &&& mod)
  let need := goal%mod + mod
  return combine entries.size entries.size (fun i => entries.getD i 0)
    (fun j => (need - entries.getD j 0) % mod)

/-- The proposed matches. -/
@[expose]
def initialReport : Report :=
  eval% ((delta% initialProposal) (delta% propose) (delta% initialPages))

/-- Compare the two copies using the recorded rectangles. -/
@[expose]
def initialRule : Rule := rule 3 initialMenu initialMenu initialReport.2

end ConductorDescent.Census24
