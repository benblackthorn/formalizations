module

public import Cyc22DigitsLabelCentralFlatQuadSevenBareSums

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic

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

/-- Exact replacement of a signed full-field sum, including the
factor minus two. This predicate is linear in the full test. -/
abbrev Costs (D J : Keys) (g : F → F) : Prop :=
  (∑ x, strip D J x * g x) =
    -2 * ∑ x ∈ Low.nodes D J, Low.roots (Low.fixed D J) x * g x

variable {D J : Keys} {p q r g : F → F}

theorem Costs.monomial (k : ℕ) (hl : (Low.fixed D J).card + k < 10) :
    Costs D J (fun x => x^k) := by
  have e := Low.project k hl (Low.nodes D J)
  unfold Costs
  unfold Low.striped Low.small at e
  simpa only [strip,mark,mul_assoc,mul_left_comm,mul_comm] using e

theorem Costs.add (a : Costs D J p) (b : Costs D J q) :
    Costs D J (fun x => p x + q x) := by
  unfold Costs
  simp only [mul_add,Finset.sum_add_distrib]
  rw [a,b]

theorem Costs.scale (h : Costs D J p) (a : F) :
    Costs D J (fun x => a * p x) := by
  unfold Costs
  calc
    _ = a * ∑ x, strip D J x * p x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = _ := by
      rw [h,mul_left_comm a (-2),Finset.mul_sum _ _ a]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Costs.triple (hp : Costs D J p) (hq : Costs D J q) (hr : Costs D J r)
    (m a b c : F) (hm : m ≠ 0)
    (e : ∀ x, m * g x = a * p x + b * q x + c * r x) :
    Costs D J g := by
  have h := ((hp.scale a).add (hq.scale b)).add (hr.scale c)
  have eq : (fun x => m * g x) = (fun x => a*p x + b*q x + c*r x) := funext e
  rw [← eq] at h
  have he := h.scale (m⁻¹)
  simpa only [← mul_assoc,inv_mul_cancel₀ hm,one_mul] using he

/-- Multiplying a test by the square of a difference uses exactly
two additional degrees in the variable of summation. -/
theorem Costs.square (h₀ : Costs D J (fun x => x^0 * g x))
    (h₁ : Costs D J (fun x => x^1 * g x))
    (h₂ : Costs D J (fun x => x^2 * g x)) (v : F) :
    Costs D J (fun x => (x-v)^2 * g x) := by
  exact h₀.triple h₁ h₂ 1 (v^2) (-2*v) 1 one_ne_zero (fun x => by ring)

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
