module

public import Cyc22PaleySevenFiveWitness

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

theorem centre0 (q : C22ProjectiveRoot) (g : F) :
    majorAt q g true 0 = 0 := by
  unfold majorAt
  rw [show (0:F)*2 = 0 by decide]
  simp only [even_zero]
  simp [ansatz,coef0,coef1,coef2]
  right
  ring

theorem centre1 (q : C22ProjectiveRoot) {g : F} (hg : g ≠ 0) :
    majorAt q g true 1 + minorAt q g 1 = 0 := by
  have h := root_at q hg
  unfold quintic at h
  unfold majorAt minorAt
  rw [show (1:F)*2 = 2 by decide]
  simp only [even2_eval]
  simp [ansatz,coef0,coef1,coef2]
  generalize evenWave q g 1 = x at h ⊢
  linear_combination oddWave q g 1 * (2*x-3) * h

theorem centre2 (q : C22ProjectiveRoot) {g : F} (hg : g ≠ 0) :
    majorAt q g true 2 + minorAt q g 2 = 0 := by
  have h := root_at q hg
  unfold quintic at h
  unfold majorAt minorAt
  rw [show (2:F)*2 = 4 by decide]
  simp only [even2_eval,even4_eval,odd2_eval]
  simp [ansatz,coef0,coef1,coef2]
  generalize evenWave q g 1 = x at h ⊢
  linear_combination oddWave q g 1 * (2*x^3+2*x^2-13*x+4) * h

theorem centre3 (q : C22ProjectiveRoot) {g : F} (hg : g ≠ 0) :
    majorAt q g true 3 - minorAt q g 3 = 0 := by
  have h := root_at q hg
  unfold quintic at h
  unfold majorAt minorAt
  rw [show (3:F)*2 = -5 by decide,even_neg]
  simp only [even3_eval,even5_eval,odd3_eval]
  simp [ansatz,coef0,coef1,coef2]
  generalize evenWave q g 1 = x at h ⊢
  linear_combination oddWave q g 1 * (2*x^4+2*x^3-15*x^2+2*x+5) * h

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
