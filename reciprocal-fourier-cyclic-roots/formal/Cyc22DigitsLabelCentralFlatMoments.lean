module

public import Cyc22DigitsLabelCentralFlatOrbitList
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Twice the residue less one. -/
abbrev offset (x : F) := 2*x-1
/-- Product of a residue and its predecessor. -/
abbrev chargeAt (a : F) := a*(a-1)
/-- Sum of the charges of a key set. -/
abbrev baseSum (C : Keys) := ∑ a ∈ C, chargeAt a
/-- Charge-weighted first moment of the keys. -/
abbrev turn (C : Keys) := ∑ a ∈ C, chargeAt a * a
/-- Sum of the squares of the charges. -/
abbrev spread (C : Keys) := ∑ a ∈ C, (chargeAt a)^2
/-- Charge-weighted third moment of the keys. -/
abbrev thirdTurn (C : Keys) := ∑ a ∈ C, chargeAt a * a^3
/-- Difference of powers at opposite offsets from a scaled residue. -/
abbrev ray (j : ℕ) (u a : F) := (u*a+(a-1))^j - (u*a-(a-1))^j

/-- Only genuine integer-vector equalities give a collision.
No finite-field moments enter the definition. -/
structure Collision (C : Keys) (s t : F) : Prop where
  band : InBand 1 0 C
  apart : s ≠ t
  equal : stencil C s = stencil C t

variable {C : Keys} {s t : F}

theorem Collision.swap (h : Collision C s t) : Collision C t s :=
  ⟨h.band,h.apart.symm,h.equal.symm⟩

theorem Collision.ordinary (h : Collision C s t) : Ordinary s :=
  ordinary_marks h.band.vn h.apart h.equal

theorem offset_inj : Function.Injective offset := by
  intro x y he
  apply mul_left_cancel₀ (by decide : (2 : F) ≠ 0)
  simpa only [offset,sub_add_cancel] using congrArg (fun a : F => a+1) he

theorem pull_moment (C : Keys) (x : F) (j : ℕ) :
    pairWith (fun i => (offset i)^j) (drift C x) = ∑ a ∈ C, ray j (offset x) a := by
  rw [pair_drift]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ray,show offset (a*x) = offset x*a+(a-1) by unfold offset; ring,
    show offset (1+a*(x-1)) = offset x*a-(a-1) by unfold offset; ring]

theorem Collision.constraint (h : Collision C s t) (j : ℕ) :
    (∑ a ∈ C, (ray j (offset s) a - ray j (offset t) a)) = 0 := by
  have he := (interior_eq C h.ordinary h.swap.ordinary).mp h.equal
  rw [Finset.sum_sub_distrib,← pull_moment,← pull_moment,he,sub_self]

theorem Collision.gap (h : Collision C s t) : offset s - offset t ≠ 0 :=
  sub_ne_zero.mpr (offset_inj.ne h.apart)

theorem Collision.base (h : Collision C s t) : baseSum C = 0 := by
  have k (a u v : F) : ray 2 u a - ray 2 v a = 4*(u-v)*chargeAt a := by
    unfold ray chargeAt
    ring
  have he := h.constraint 2
  simp only [k,← Finset.mul_sum] at he
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by decide : (4 : F) ≠ 0) h.gap)

theorem Collision.turn_zero (h : Collision C s t) :
    (offset s + offset t) * turn C = 0 := by
  have k (a u v : F) : ray 3 u a - ray 3 v a =
      (6*(u-v)*(u+v))*(chargeAt a*a) := by
    unfold ray chargeAt
    ring
  have he := h.constraint 3
  simp only [k,← Finset.mul_sum] at he
  rw [mul_assoc] at he
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by decide : (6 : F) ≠ 0) h.gap)

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
