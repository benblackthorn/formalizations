module

public import Cyc22DigitsLabelCentralFlatJetDuoSectorFour

public import Cyc22DigitsLabelCentralFlatQuadTotals
import Mathlib.Algebra.BigOperators.Fin

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Unit: one ordered pair of actual masks with b=4, e=5 and
r=0. Charge the opposite impression only when not itself a C
impression. The simultaneous support condition is separate. -/
theorem sector_five (q : C22ProjectiveRoot) : SectorCheck q 5 := by
  intro f z
  rw [price_closed]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change 4840*deckPrice f 0 + (4840*deckPrice f 1 +
    (9680*deckPrice f 2 + (9680*deckPrice f 3 + 0))) =
    145200*f (0,0)+77440*f (1,0)+77440*f (0,1)+174240*f (2,1)+0*z
  rw [value0,value1,value2,value3]
  ring

theorem after_five {q : C22ProjectiveRoot} (six : SectorCheck q 6) (seven : SectorCheck q 7) :
    FrontHistogram q ∧ FrontJoint q := by
  apply after_four
  intro i h₀ h₁ h₂ h₃ h₄
  by_cases hi : i = 5
  · rw [hi]
    exact sector_five q
  by_cases hk : i = 6
  · rw [hk]
    exact six
  have hs : i = 7 := by
    fin_cases i <;> first | rfl | contradiction
  rw [hs]
  exact seven

theorem bridge_five {q : C22ProjectiveRoot} (six : SectorCheck q 6) (seven : SectorCheck q 7)
    (he : ElevenCounts q) (hb : FiveBands) :
    -(c22PhysicalProjectiveDecone q).projectiveRankEuler = (495308262856 : ℤ) ∧
      (c22ActualCanonicalDenseBalancedLabels q).card = 3968800 :=
  original_numerics (after_five six seven).1 (after_five six seven).2 he hb

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
