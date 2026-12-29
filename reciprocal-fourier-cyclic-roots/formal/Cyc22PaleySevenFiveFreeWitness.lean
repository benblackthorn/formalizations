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

theorem apart2 (q : C22ProjectiveRoot) {g : F} (hg : g ≠ 0) :
    majorAt q g false 2 + minorAt q g 2 = 0 := by
  have h := root_at q hg
  unfold quintic at h
  unfold majorAt minorAt
  rw [show (2:F)*2 = 4 by decide]
  simp only [even2_eval,even4_eval,odd2_eval]
  simp [ansatz,coef0,coef1,coef2]
  generalize evenWave q g 1 = x at h ⊢
  linear_combination oddWave q g 1 * (4*x^3-10*x^2-9*x+10) * h

theorem apart3 (q : C22ProjectiveRoot) {g : F} (hg : g ≠ 0) :
    majorAt q g false 3 - minorAt q g 3 = 0 := by
  have h := root_at q hg
  unfold quintic at h
  unfold majorAt minorAt
  rw [show (3:F)*2 = -5 by decide,even_neg]
  simp only [even3_eval,even5_eval,odd3_eval]
  simp [ansatz,coef0,coef1,coef2]
  generalize evenWave q g 1 = x at h ⊢
  linear_combination oddWave q g 1 * (4*x^4-10*x^3-13*x^2+20*x+7) * h

theorem apart4 (q : C22ProjectiveRoot) {g : F} (hg : g ≠ 0) :
    majorAt q g false 4 - minorAt q g 4 = 0 := by
  have h := root_at q hg
  unfold quintic at h
  unfold majorAt minorAt
  rw [show (4:F)*2 = -3 by decide,even_neg]
  simp only [even4_eval,even3_eval,odd4_eval]
  simp [ansatz,coef0,coef1,coef2]
  generalize evenWave q g 1 = x at h ⊢
  linear_combination oddWave q g 1 * (-3*x^3+4*x^2-8*x+2) * h

theorem apart5 (q : C22ProjectiveRoot) {g : F} (hg : g ≠ 0) :
    majorAt q g false 5 + minorAt q g 5 = 0 := by
  have h := root_at q hg
  unfold quintic at h
  unfold majorAt minorAt
  rw [show (5:F)*2 = -1 by decide,even_neg]
  simp only [even5_eval,odd5_eval]
  simp [ansatz,coef0,coef1,coef2]
  generalize evenWave q g 1 = x at h ⊢
  linear_combination oddWave q g 1 * (-3*x^4+5*x^2+4*x+7) * h

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
