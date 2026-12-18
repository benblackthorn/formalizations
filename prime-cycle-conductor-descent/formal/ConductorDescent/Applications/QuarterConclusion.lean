module

import ConductorDescent.Applications.QuarterLists0
public import ConductorDescent.Applications.QuarterLists3
import ConductorDescent.Applications.QuarterLists6
import ConductorDescent.Applications.QuarterLists10

/-!
# Excluding impure pairs over the twenty-five-letter alphabet

Any impure pair satisfying the inventory restrictions would give
refinements at four and eight columns in one of the 182 comparisons.
None admits the required refinements.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem closed : Closed groups := by
  have h := closed0.join closed1
  have h := h.join closed2
  have h := h.join closed3
  have h := h.join closed4
  have h := h.join closed5
  have h := h.join closed6
  have h := h.join closed7
  have h := h.join closed8
  have h := h.join closed9
  have h := h.join closed10
  have h := h.join closed11
  have h := h.join closed12
  exact h.join closed13

theorem excluded : Exclusion False Restricted := Quarter.exclusion closed

end ConductorDescent.Pentagon.Quarter
