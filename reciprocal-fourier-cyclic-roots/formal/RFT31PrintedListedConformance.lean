module

public import RFT31PrintedListedStatement
import RFT31LiteralAndOrbitConformance

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered

/-- Project the printed parameter arm without asserting the stronger actual-point arm. -/
theorem printed_listed_conforms : PrintedListedClauses := by
  obtain ⟨hl, hu, hm⟩ := literal_and_orbit_conforms
  refine ⟨hl, hu.2.1, hu.2.2, ?_⟩
  intro j hj ζ ω hζ hω t ht
  exact (hm j hj ζ ω hζ hω).1 t ht

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered
