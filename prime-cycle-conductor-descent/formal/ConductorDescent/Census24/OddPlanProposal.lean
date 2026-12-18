module

public import ConductorDescent.Census24.OddInventory

/-!
# Preparing the inventory data for one prime

Compute the template lists once before processing the shorter
list of palettes. None of these computations enters the proof
of the inventory criterion.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset
open Packed renaming Group → Template

/-- A possible sign assignment on two lists of occupied labels. -/
abbrev Assign := ℕ → List ℕ → List ℕ → List ℕ → ℕ

/-- Prepare the input to both levels of the inventory test. -/
@[expose]
def planProposal (sign : Assign) (pal : Assign → ℕ → List Palette × ℕ)
    (cuts : Assign → (ℕ → List Template) → ℕ → List ℕ → Record)
    (rows : ℕ → List Template) (q : ℕ) : Plan :=
  let u := pal sign q
  let ts := (List.range 5).map rows
  let make := cuts sign (fun i => ts.getD i []) q
  (u.1,u.2,u.1.map make)

end ConductorDescent.Census24.OddLabels
