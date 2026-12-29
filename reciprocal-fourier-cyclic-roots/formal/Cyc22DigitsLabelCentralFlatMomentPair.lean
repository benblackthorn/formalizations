module

import Cyc22SixColumnSign
public import Cyc22DigitsLabelCentralFlatMomentCut

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open C22Digits.Center (marks)
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {C : Keys} {s t x z : F}

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns
  renaming choice → square_split

theorem Collision.positive_radius (h : Collision C s t) (ht : turn C ≠ 0) :
    offset s ≠ 0 := by
  intro he
  have hz := h.opposite ht
  rw [he,neg_zero] at hz
  exact h.apart (offset_inj (he.trans hz.symm))

theorem Collision.not_unit (h : Collision C s t) : offset s ^ 2 ≠ 1 := by
  intro he
  have hp : 4 * (s*(s-1)) = (0 : F) := by
    rw [show 4 * (s*(s-1)) = offset s ^ 2 - 1 by unfold offset; ring,he,sub_self]
  exact mul_ne_zero (by decide : (4 : F) ≠ 0)
    (mul_ne_zero h.ordinary.1 (sub_ne_zero.mpr h.ordinary.2)) hp

theorem Collision.square_class (h : Collision C s t) (ht : turn C ≠ 0) :
    (offset s ^ 2)^5 = 1 := by
  rw [show (offset s ^ 2)^5 = (offset s ^ 5)^2 by ring]
  rcases marks (h.positive_radius ht) with a|a <;> rw [a.1] <;> decide

/-- All collisions at a given nonzero turn use one and the
same unordered pair. Necessity alone does not give existence. -/
theorem Collision.locate (h : Collision C s t) (ht : turn C ≠ 0)
    (k : Collision C x z) : x = s ∨ x = t := by
  have he := mul_right_cancel₀ (h.radius_unit ht) ((k.radius ht).trans (h.radius ht).symm)
  rcases square_split he with h₁|h₂
  · exact .inl (offset_inj h₁)
  · exact .inr (offset_inj (h₂.trans (h.opposite ht).symm))

theorem Collision.same_pair (h : Collision C s t) (ht : turn C ≠ 0)
    (k : Collision C x z) : ({x,z} : Keys) = {s,t} := by
  rcases h.locate ht k with e|e <;> rcases h.locate ht k.swap with f|f
  · exact (k.apart (e.trans f.symm)).elim
  · rw [e,f]
  · rw [e,f,Finset.pair_comm]
  · exact (k.apart (e.trans f.symm)).elim

theorem Collision.fibre_two (h : Collision C s t) (ht : turn C ≠ 0) :
    fibreAt C s = {s,t} := by
  ext i
  rw [at_mem,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro he
    by_cases hs : i = s
    · exact .inl hs
    exact h.locate ht (show Collision C i s from ⟨h.band,hs,he.symm⟩)
  · exact fun e => e.elim (fun hx => by rw [hx]) (fun hx => hx.symm ▸ h.equal)

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
