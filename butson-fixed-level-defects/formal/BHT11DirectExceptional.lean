module

public import BHT11LevelsStatement

import BHT11DirectDot

public section

noncomputable section
namespace BHT11Direct.Small
open BHT11Amplify BHT11Levels BHT11Direct.Ground

/-- No choice of a prime divisor, primitive alphabet generator, anchor or height. -/
theorem alphabet {q : ℕ} (h : exceptional q) : equalAt q := by
  intro I fi ne A ht hd
  refine le_antisymm ?_ (scalar_lower A)
  unfold rational
  rw [literal,literal]
  exact scalar_upper _ _ (project h A ht hd.1)

end BHT11Direct.Small
