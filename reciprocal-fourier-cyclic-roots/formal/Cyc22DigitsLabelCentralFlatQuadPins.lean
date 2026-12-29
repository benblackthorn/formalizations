module

public import Cyc22DigitsLabelCentralFlatQuadPinTotals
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

/-- Actual ordered masks. The weight of a pocket is
11 times its slope multiplicity times 2·2·11·10.
Both the physical pair and its exact complement are charged. -/
theorem punctured_total (q : C22ProjectiveRoot) (f : Tariff) (z : ℤ) :
    (∑ p ∈ punctured, taggedPrice q f z p) =
      871200*f (0,0)+387200*f (1,0)+387200*f (0,1)+871200*f (2,1) := by
  rw [punctured_price]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change 24200*pairedPrice f 0 + (24200*pairedPrice f 1 +
    (48400*pairedPrice f 2 + (48400*pairedPrice f 3 + 0))) = _
  rw [puncture_value0,puncture_value1,puncture_value2,puncture_value3]
  ring

/-- Sector-six masks with columns outside both pin families. -/
abbrev bareSix (q : C22ProjectiveRoot) :=
  (sectorMasks q 6).filter fun p => p.2 ∉ pinsC ∪ pinsR

theorem six_union (q : C22ProjectiveRoot) :
    sectorMasks q 6 = punctured ∪ bareSix q ∧ Disjoint punctured (bareSix q) := by
  constructor
  · ext p
    rw [Finset.mem_union,punctured_mem q,bareSix,Finset.mem_filter]
    by_cases hp : p.2 ∈ pinsC ∪ pinsR <;> simp only [hp,not_true_eq_false,not_false_eq_true,
      and_true,and_false,or_false,false_or]
  apply Finset.disjoint_left.mpr
  intro p hp hr
  exact (Finset.mem_filter.mp hr).2 ((punctured_mem q).mp hp).2

/-- Only the non-punctured remainder, on the original carrier.
This is an obligation, not an assumption used in punctured_total. -/
abbrev BareSixCheck (q : C22ProjectiveRoot) :=
  ∀ (f : Tariff) (z : ℤ),
    (∑ p ∈ bareSix q, taggedPrice q f z p) = 48400*f (0,0)+48400*f (0,1)

theorem six_from_bare {q : C22ProjectiveRoot} (h : BareSixCheck q) : SectorCheck q 6 := by
  intro f z
  rw [(six_union q).1,Finset.sum_union (six_union q).2,punctured_total,h]
  change _ = (871200+48400)*f (0,0)+387200*f (1,0)+(387200+48400)*f (0,1)+
    871200*f (2,1)+0*z
  ring

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
