module

public import BHP9PrintedStatement

import BHP9PrintedSolution
import Mathlib.Order.Filter.AtTopBot.Basic

public section

namespace BHP9.Printed.ExactEdition

open BHT1TensorStatement (full primed)

/-- Both ratio bounds and a common positive height on the literal twelve-clock board. -/
theorem rate_at_twelve :
    decay (K 12) (fun _ _ => (0,0)) ∧
    ∃ r : ℕ, 0 < r ∧
      0 < full Complex.ofRealHom (K 12) r ∧
      0 < primed Complex.ofRealHom (K 12) (fun _ _ => (0,0)) r := by
  have bound : decay (K 12) (fun _ _ => (0,0)) :=
    (BHP9.Printed.ExactEdition.answer.2.2.2 12 (dvd_refl 12)).1
  refine ⟨bound, ?_⟩
  obtain ⟨_, _, eventual⟩ := bound
  obtain ⟨r, later⟩ := Filter.eventually_atTop.mp eventual
  have hr := later r (le_refl r)
  exact ⟨r, hr.1, hr.2.1, hr.2.2.1⟩

end BHP9.Printed.ExactEdition
