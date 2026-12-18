module

public import ConductorDescent.NineMotion.Middle.Verify
import ConductorDescent.NineMotion.Middle.Even0
import ConductorDescent.NineMotion.Middle.Even8000
import ConductorDescent.NineMotion.Middle.Even16000
import ConductorDescent.NineMotion.Middle.Even24000
import ConductorDescent.NineMotion.Middle.Even32000
import ConductorDescent.NineMotion.Middle.Even40000
import ConductorDescent.NineMotion.Middle.Even48000
import ConductorDescent.NineMotion.Middle.Even56000
import ConductorDescent.NineMotion.Middle.Even64000
import ConductorDescent.NineMotion.Middle.Even72000

/-!
# The full interval for zero skew
-/

public section

namespace ConductorDescent.NineMotion.Middle.Certificates

open Panel Catalogue

theorem even : interval Listed 0 limit := by
  have h0 := zero0
  have h1 := h0.join zero8000
  have h2 := h1.join zero16000
  have h3 := h2.join zero24000
  have h4 := h3.join zero32000
  have h5 := h4.join zero40000
  have h6 := h5.join zero48000
  have h7 := h6.join zero56000
  have h8 := h7.join zero64000
  exact h8.join zero72000

end ConductorDescent.NineMotion.Middle.Certificates
