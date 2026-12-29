module

public import Cyc22DigitsLabelCentralFlatJetMove
import Mathlib.Algebra.BigOperators.Ring.Finset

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

theorem changed_three (h a x y z : F) :
    ![changeKey h a x,changeKey h a y,changeKey h a z] = changeThree h a ![x,y,z] := by
  funext i
  fin_cases i <;> rfl

variable (h : F) {a : F} (ha : a ≠ 0)
include ha

theorem pull_key (g : F → F) : (∑ x, g x) = ∑ x, g (changeKey h a x) :=
  (Equiv.sum_comp (changeEquiv h ha) g).symm

theorem pull_three (g : F → F → F → F) :
    (∑ x, ∑ y, ∑ z, g x y z) =
      ∑ x, ∑ y, ∑ z, g (changeKey h a x) (changeKey h a y) (changeKey h a z) := by
  rw [pull_key h ha (fun x => ∑ y, ∑ z, g x y z)]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [pull_key h ha (fun y => ∑ z, g (changeKey h a x) y z)]
  exact Finset.sum_congr rfl (fun y _ =>
    pull_key h ha (g (changeKey h a x) (changeKey h a y)))

/-- An affine move acts on all three *shared* frequencies. -/
theorem pull_whole (N : Keys) (f : Labels → F) :
    Whole (changeKeys h a N) f = a^6 * Whole N (fun x => f (changeThree h a x)) := by
  let w := fieldInk (changeKeys h a N)
  let g := fun x y z => w x * w y * w z *
    (vdm ![x,y,z] * vdm ![x,y,z] * f ![x,y,z])
  change (∑ x, ∑ y, ∑ z, g x y z) = _
  rw [pull_three h ha g]
  simp only [g,w,change_sign h ha,changed_three,change_vdm,Whole,wholeRate,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  refine Finset.sum_congr rfl (fun y _ => ?_)
  refine Finset.sum_congr rfl (fun z _ => ?_)
  ring

theorem pull_linear (N : Keys) (f : Labels → F) (b c : F)
    (e : ∀ x, f (changeThree h a x) = b + c*f x) :
    Whole (changeKeys h a N) f = a^6 * (b*Whole N flatWeight + c*Whole N f) := by
  rw [pull_whole h ha]
  refine congrArg (a^6 * ·) ?_
  simp only [Whole,wholeRate,flatWeight,Function.const_apply,e,Finset.mul_sum,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  refine Finset.sum_congr rfl (fun y _ => ?_)
  refine Finset.sum_congr rfl (fun z _ => ?_)
  ring

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
