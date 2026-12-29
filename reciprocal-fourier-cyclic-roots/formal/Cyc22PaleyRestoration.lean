module

import Cyc22SixSingleCircle
public import Cyc22PaleyUndoShift
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Insert

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle
  renaming wave_separates → capWave_injective

/-- Do not assume the equation at the inserted site. Its defect is the
coefficient of one nonconstant character on the right. -/
theorem probe_with_defect {q : C22ProjectiveRoot} {C D X : Keys} {y z l : F}
    {A B : Signal} (a : TwoHoles C D z l)
    (v : ChannelsAt q X {y} C D A B) {x : F} (hx : x ∉ X) :
    B y * capWave q (z*y) *
        signedWave q (recentre z C) (recentre z (insert l D)) (y-x) =
      ft q A z + (ft q A l - ft q B l) * capWave q ((z-l)*x) := by
  have hl : l ∉ D := fun e => a.no_second (Finset.mem_union.mpr (.inr e))
  have hs (r s t : ℂ) : r - (s+t) = r - t - s := by ring
  rw [signedWave,← probe_spectrum q v.right,Finset.sum_insert hl,
    hs,probe_spectrum q v.right]
  have hr := two_probe a v hx
  rw [signedWave] at hr
  rw [hr,probe]
  ring

theorem missing_relation {q : C22ProjectiveRoot} {C D X : Keys} {y z l : F}
    {A B : Signal} (a : TwoHoles C D z l)
    (v : ChannelsAt q X {y} C D A B) {x u : F} (hx : x ∉ X) (hu : u ∉ X) (hne : x ≠ u)
    (he : signedWave q (recentre z C) (recentre z (insert l D)) (y-x) =
      signedWave q (recentre z C) (recentre z (insert l D)) (y-u)) :
    ft q A l = ft q B l := by
  have hs := probe_with_defect a v hx
  rw [he,probe_with_defect a v hu] at hs
  by_contra h
  apply hne
  apply mul_left_cancel₀ (sub_ne_zero.mpr a.distinct)
  apply capWave_injective q
  exact mul_left_cancel₀ (sub_ne_zero.mpr h) (add_left_cancel hs.symm)

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
