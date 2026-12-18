module

public import ConductorDescent.Applications.QuarterFinish
public import ConductorDescent.Applications.PanelCoverage
import ConductorDescent.Census24.PositiveComplete
import ConductorDescent.Applications.PentagonPartners

/-!
# From closed panels to the exclusion at twenty-five

The positivity test represents both rows of a surviving
pair. Thus a closed comparison for every listed panel
rules out the last refinement at alphabet twenty-five.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem shut {g : Group} (h : Shut g) : ¬ Open g := by
  rintro ⟨x,hx,y,hy,he,A,B,ha,hm,hp,hq⟩
  have hn : Matches False (parent (m := 4) B) (parent (m := 4) A) :=
    ⟨hm.right,hm.left,Grid.swapped hm.linked⟩
  exact h x hx y hy (passed he) _ _
    (Positive.represented hm he.left hp) (Positive.represented hn he.right hq)
    ⟨hm,A,B,ha,rfl,rfl⟩

theorem exclusion (h : ∀ g ∈ groups, Shut g) : Exclusion False Restricted :=
  Panels.exclusion fun g hg => shut (h g hg)

end ConductorDescent.Pentagon.Quarter
