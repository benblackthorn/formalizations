module

public import Cyc22DigitsLabelCentralFlatJetProgression

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {y : Labels} {v : F} {b : Vec ℂ}

/-- Three phases with coefficients represented by words fixed
under square units. No general prime-minor statement is needed. -/
theorem independent (hy : Clean y) (hv : v ≠ 0) (hs : SteadyVec q b)
    (hb : b ≠ 0) : act (wave q y v) b ≠ 0 := by
  obtain ⟨a,ha⟩ := travel q y v hs
  intro h
  have hp : priceAt q 1 a = 0 := by rw [ha 1 (one_pow _),one_mul,h]
  have hz (k : F) (hk : k^5 = 1) : act (wave q y (k*v)) b = 0 := by
    rw [← ha k hk]
    exact transfer q hp (square_key hk)
  exact progression_ne q y v hy hv (three_zero hb h (hz 3 (by decide)) (hz 5 (by decide)))

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
