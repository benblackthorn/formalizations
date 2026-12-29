module

public import Cyc22DigitsLabelCentralFlatQuadSevenInterpolation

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

variable {Y T D J : Keys} {q : C22ProjectiveRoot}

theorem cost_scaled {g : F → F} (h : Costs D J g) (a : F) :
    (∑ x, a * strip D J x * g x) =
      -2 * ∑ x ∈ Low.nodes D J, a * Low.roots (Low.fixed D J) x * g x := by
  simp only [mul_assoc,← Finset.mul_sum]
  unfold Costs at h
  simp only [strip,mul_assoc] at h
  rw [h,mul_left_comm a (-2)]

theorem cost_twice (g : F → F → F) (hc : ∀ v, Costs D J (fun x => g x v))
    (hs : ∀ x v, g x v = g v x) :
    (∑ x, ∑ v, strip D J x * strip D J v * g x v) =
      -2 * (-2 * ∑ x ∈ Low.nodes D J, ∑ v ∈ Low.nodes D J,
        Low.roots (Low.fixed D J) x * Low.roots (Low.fixed D J) v * g x v) := by
  let s := strip D J
  let z := Low.roots (Low.fixed D J)
  let N := Low.nodes D J
  have hi (x : F) : (∑ v, s x*s v*g x v) = -2 * ∑ v ∈ N, s x*z v*g x v := by
    refine cost_scaled (D:=D) (J:=J) (g:=fun v => g x v) ?_ (s x)
    rw [show (fun v => g x v) = (fun v => g v x) from funext (hs x)]
    exact hc x
  have ho (v : F) : (∑ x, s x*z v*g x v) = -2 * ∑ x ∈ N, z x*z v*g x v := by
    simp_rw [mul_comm _ (z v)]
    exact cost_scaled (hc v) (z v)
  change (∑ x, ∑ v, s x*s v*g x v) = -2 * (-2 * ∑ x ∈ N, ∑ v ∈ N, z x*z v*g x v)
  simp_rw [hi]
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp_rw [ho]
  rw [← Finset.mul_sum,Finset.sum_comm]

theorem double_project (f : Frame Y T D J) (w : Singular q Y T D J)
    (h : (J \ D).card = 2) (i : Fin 3) :
    (∑ x ∈ Low.nodes D J, ∑ v ∈ Low.nodes D J,
      Low.roots (Low.fixed D J) x * Low.roots (Low.fixed D J) v *
        pairCost Y T D J i x v) = 0 := by
  have e := cost_twice (pairCost Y T D J i) (pair_cost f h i) (pairCost_flip Y T D J i)
  have hz : (∑ x, ∑ v, strip D J x * strip D J v * pairCost Y T D J i x v) = 0 := by
    simpa only [pairCost,mul_assoc] using double_signed f w h i
  rw [hz] at e
  have hn : (-2:F) ≠ 0 := by decide
  exact (mul_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left hn)).resolve_left hn

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
