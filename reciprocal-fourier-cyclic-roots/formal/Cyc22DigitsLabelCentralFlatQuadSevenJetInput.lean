module

public import Cyc22DigitsLabelCentralFlatQuadSevenOmission

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Exterior

open Low

variable {Y T D J : Keys} {q : C22ProjectiveRoot}

theorem physical_lead (q : C22ProjectiveRoot) : Low.Leading q := by
  intro Y T D J f w
  rw [Low.signed_zero_iff f,← Low.reduced_zero_iff f.d f.j]
  have hu : Low.bracket D J (fun _ => 1) = 0 := bracket_vanish f w 0
  simpa only [Low.bracket,Low.reduced,mul_one] using hu

/-- Difference of the two row key totals. -/
abbrev gradient (Y T : Keys) := Low.total T - Low.total Y

/-- Linear test evaluated on the two column key totals. -/
abbrev offset (Y T D J : Keys) := line Y T (Low.total J) (Low.total D)

theorem physical_linear (f : Frame Y T D J) (w : Singular q Y T D J) :
    gradient Y T * Low.bracket D J id = 0 := by
  have he : omitted Y T D J 1 = (fun v => 0*v^2 + gradient Y T*v + offset Y T D J) := by
    funext v
    change line Y T (Low.total J-v) (Low.total D-v) = _
    unfold offset line gradient
    ring
  have hz := bracket_vanish f w 1
  rw [he,bracket_polynomial,bracket_one (physical_lead q) f w] at hz
  simpa only [zero_mul,mul_zero,zero_add,add_zero] using hz

theorem bracket_affine (D J : Keys) (g : F → F) (a b c : F) :
    bracket D J (fun v => g v + a*(b*v) + c) =
      bracket D J g + a*(b*bracket D J id) + c*bracket D J (fun _ => 1) := by
  unfold bracket
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  simp only [id_eq]
  ring

theorem physical_square (f : Frame Y T D J) (w : Singular q Y T D J) :
    Low.bracket D J (Low.quadratic Y T D J) = 0 := by
  let a := offset Y T D J
  let b := gradient Y T
  let s := Low.total D
  have he : omitted Y T D J 2 =
      (fun v => Low.quadratic Y T D J v +
        (30*(a+b*s))*(b*v) + 15*(a^2-b^2*s^2)) := by
    funext v
    change curve Y T (Low.total J-v) (Low.total D-v)
      (Low.second J-v^2) (Low.second D-v^2) = _
    dsimp only [curve,a,b,s,offset,line,gradient,Low.quadratic,Low.removed]
    ring
  have hz := bracket_vanish f w 2
  have hb : b * Low.bracket D J id = 0 := physical_linear f w
  rw [he,bracket_affine,hb,bracket_one (physical_lead q) f w] at hz
  simpa only [mul_zero,add_zero] using hz

/-- Three necessary low coefficients derived from the actual
singular channels. No upper cardinality or sixth jet is used. -/
theorem physical_jets (q : C22ProjectiveRoot) : Low.Jets q where
  leading := physical_lead q
  linear := fun f w => physical_linear f w
  square := fun f w => physical_square f w

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
