module

public import Cyc22DigitsLabelCentralFlatQuadSevenWeight

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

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

namespace Low

variable {D J : Keys} {v : F}

/-- Singleton keys selected with the negative sign. -/
@[expose] def nodes (D J : Keys) : Keys := D ∩ J

/-- Double keys together with holes; equivalently the symmetric
difference of the omitted positive and selected negative sets. -/
@[expose] def fixed (D J : Keys) : Keys := (D ∪ J) \ (D ∩ J)

/-- Sum after the leading singleton projection, with the ordered
discriminant convention in weight_one and weight_two. -/
@[expose] def reduced (D J : Keys) : F :=
  ∑ v ∈ nodes D J, weight (fixed D J) ((nodes D J).erase v)

theorem fixed_outside (D J : Keys) (v : F) :
    roots (fixed D J) v * roots (D ∪ J)ᶜ v = roots (nodes D J)ᶜ v := by
  have hd : Disjoint (fixed D J) (D ∪ J)ᶜ := by
    refine Finset.disjoint_left.mpr fun i hi he => ?_
    exact Finset.mem_compl.mp he (Finset.mem_sdiff.mp hi).1
  have hu : fixed D J ∪ (D ∪ J)ᶜ = (nodes D J)ᶜ := by
    ext x
    simp only [fixed,nodes,Finset.mem_union,Finset.mem_compl,Finset.mem_sdiff,Finset.mem_inter]
    tauto
  unfold roots rootProduct
  rw [← Finset.prod_union hd,hu]

theorem cross_value (D J : Keys) (v : F) :
    roots Dᶜ v * roots Jᶜ v = roots (nodes D J)ᶜ v * roots (D ∪ J)ᶜ v := by
  unfold nodes roots rootProduct
  rw [Finset.compl_union,Finset.compl_inter,Finset.prod_union_inter]

theorem weight_value (hv : v ∈ nodes D J) :
    weight (fixed D J) (nodes D J) * (roots Dᶜ v * roots Jᶜ v) =
      (-1:F)^((nodes D J).card-1) * weight (fixed D J) ((nodes D J).erase v) := by
  rw [weight_erase (fixed D J) hv,Finset.card_erase_of_mem hv,cross_value]
  let z := (-1:F)^((nodes D J).card-1) * weight (fixed D J) ((nodes D J).erase v)
  calc
    _ = z * ((roots (fixed D J) v * roots (D ∪ J)ᶜ v) *
        roots ((nodes D J).erase v) v) *
        (roots (nodes D J)ᶜ v * roots ((nodes D J).erase v) v) := by
      dsimp [z]
      ring
    _ = _ := by
      rw [fixed_outside,roots_outside hv]
      dsimp [z]
      ring

theorem weight_ne (D J : Keys) : weight (fixed D J) (nodes D J) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun v hv => ?_
  have h := roots_outside hv
  rw [← fixed_outside D J v] at h
  intro e
  have hz : (roots (fixed D J) v * roots (D ∪ J)ᶜ v) *
      roots ((nodes D J).erase v) v = 0 := by
    rw [mul_right_comm,e,zero_mul]
  rw [h] at hz
  exact (by decide : (-1:F) ≠ 0) hz

theorem scale_joint (D J : Keys) :
    weight (fixed D J) (nodes D J) * joint D J =
      (-1:F)^((nodes D J).card-1) * reduced D J := by
  have h : joint D J = ∑ v ∈ nodes D J, roots Dᶜ v * roots Jᶜ v := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
    by_cases hd : v ∈ D
    · have hj : v ∉ J := fun h => hv (Finset.mem_inter.mpr ⟨hd,h⟩)
      rw [roots_at (Finset.mem_compl.mpr hj),mul_zero]
    · rw [roots_at (Finset.mem_compl.mpr hd),zero_mul]
  rw [h,reduced,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ hv => weight_value hv

theorem reduced_zero_iff (hd : D.card = 5) (hj : J.card = 5) :
    reduced D J = 0 ↔ head D J = 0 := by
  rw [← joint_zero_iff hd hj]
  have h : (-1:F)^((nodes D J).card-1) ≠ 0 :=
    pow_ne_zero _ (by decide)
  have e := scale_joint D J
  constructor
  · intro hz
    rw [hz,mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (weight_ne D J)
  · intro hz
    rw [hz,mul_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left h

end Low

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
