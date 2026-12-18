module

public import ConductorDescent.Applications.QuarterReduction

/-!
# Assembling closed comparisons

The lists below follow the order of the parity reports.
Each proof of closure applies to both sides of a comparison
and hence to every pair of parents in that entry.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- No admissible pair of parents survives in any comparison on the list. -/
@[expose]
def Closed (gs : List Group) := ∀ g ∈ gs, Shut g

theorem closedNil : Closed [] := fun _ h => (List.not_mem_nil h).elim

theorem addPanel {g : Group} {gs : List Group} (h : Shut g) (hs : Closed gs) :
    Closed (g :: gs) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hm
  · exact h
  exact hs p hm

theorem Closed.join {gs hs : List Group} (h : Closed gs) (k : Closed hs) :
    Closed (gs ++ hs) := by
  intro p hp
  rcases List.mem_append.mp hp with hm | hm
  · exact h p hm
  exact k p hm

end ConductorDescent.Pentagon.Quarter
