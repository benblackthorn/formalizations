module

public import ConductorDescent.Applications.ArcBank

/-!
# Data for the parity checks

Split at ninety thousand rows or 165 retained records
where possible, keeping each group of equal keys intact.
All data are subject to the comparison and weight tests.
-/

public section

namespace ConductorDescent.Pentagon.Parity

/-- Suggested parity windows. -/
@[expose]
noncomputable def windows : List Record × List (List Nat) :=
  eval% (let zs := (delta% proposal) 90000 165
    (zs, zs.map (fun z => z.2.2.2.2.2.1)))

/-- Read one proposed window. A missing entry has zero width and weight. -/
@[expose]
noncomputable def bank (i : Nat) : Record :=
  windows.1.getD i (0,0,0,0,[],[],[])

/-- The report belonging to one proposed window. -/
@[expose]
noncomputable def report (i : Nat) := hits (bank i)

end ConductorDescent.Pentagon.Parity
