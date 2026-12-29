module

public import RFT31B30Original
public import RFT31B31Original
public import RFT31B32Original
public import RFT31A33Original
public import RFT31B34Original
public import RFT31B35Original

public section

namespace RFT31.OriginalSix.Pilot

/-- Exactly the declared rows 0,…,5 and the original shores false=A,
true=B. Avoids retains its torsion hypothesis on z. -/
theorem avoids_six : ∀ i : Fin 6, ∀ b : Bool, Avoids (six i b) := by
  intro i b
  fin_cases i <;> cases b
  · exact avoids_A30
  · exact avoids_B30
  · exact avoids_A31
  · exact avoids_B31
  · exact avoids_A32
  · exact avoids_B32
  · exact avoids_A33
  · exact avoids_B33
  · exact avoids_A34
  · exact avoids_B34
  · exact avoids_A35
  · exact avoids_B35

end RFT31.OriginalSix.Pilot
