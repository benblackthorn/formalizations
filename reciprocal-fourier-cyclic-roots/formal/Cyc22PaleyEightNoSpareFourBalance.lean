module

public import Cyc22PaleyEightNoSpareFourFactors

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic renaming H → cut3

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace FourCut

open FiveCut

variable {X Y C D : Keys} {m : CentralFold.TripleJets.Labels}

theorem small_power {i : ℕ} (h : i ≤ 9) : (∑ x : F, x^i) = 0 :=
  FiniteField.sum_pow_lt_card_sub_one F i (by rw [ZMod.card]; omega)

theorem absent_power (m : CentralFold.TripleJets.Labels) (i : ℕ) :
    powerAt (Sites m) m i = 0 := by
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [product_weight]
  simp only [Sites,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> simp

theorem complete_power (hm : center3 m = 0) (i : ℕ) (hi : i ≤ 6) :
    powerAt Finset.univ m i = 0 := by
  have p (x : F) : x^i * weight m x =
      FiveCut.factor m * (x^(i+3)+middle m*x^(i+1)+base m*x^i) := by
    rw [weighted_factor hm,cut3,pow_add,pow_add,pow_one]
    ring
  simp only [powerAt,p,← Finset.mul_sum,Finset.sum_add_distrib]
  rw [small_power (by omega : i+3 ≤ 9),small_power (by omega : i+1 ≤ 9),
    small_power (by omega : i ≤ 9)]
  ring

/-- Both quartets have opposite weighted moments through six.
The three omitted sites have *zero weight*, not opposite ownership. -/
theorem balance (f : Normal X Y C D) (hm : Clean m) (e : Sites m = missing X Y)
    (i : ℕ) (hi : i ≤ 6) : powerAt X m i = -powerAt Y m i := by
  have h : powerAt X m i + powerAt Y m i + powerAt (Sites m) m i = 0 := by
    rw [e,missing]
    unfold powerAt
    rw [← Finset.sum_union f.dis,Finset.sum_add_sum_compl]
    exact complete_power (f.center hm e) i hi
  rw [absent_power,add_zero] at h
  linear_combination h

theorem second_or_third (f : Normal X Y C D) (hm : Clean m)
    (e : Sites m = missing X Y) (a : powerAt Y m 0 = 0) (b : powerAt Y m 1 = 0)
    (c : powerAt Y m 2 = 0) : powerAt Y m 3 ≠ 0 := by
  intro d
  obtain ⟨y,hy,j⟩ := quartet f.y
  let z := y.2
  have hy' : y.1 ∈ Y := by rw [← j]; exact Finset.mem_insert_self _ _
  have s : y.1 ∉ Sites m := by
    rw [e]
    exact fun h => Finset.mem_compl.mp h (Finset.mem_union_right _ hy')
  have ne : y.1 ≠ z 0 ∧ y.1 ≠ z 1 ∧ y.1 ≠ z 2 :=
    ⟨fun h => hy.1 (h.symm ▸ in_sites z 0),fun h => hy.1 (h.symm ▸ in_sites z 1),
     fun h => hy.1 (h.symm ▸ in_sites z 2)⟩
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ne.1)
      (sub_ne_zero.mpr ne.2.1)) (sub_ne_zero.mpr ne.2.2)) (live_weight hm s)
  simp only [← j,powerAt,positions,Finset.sum_insert hy.1,three_sum hy.2] at a b c d
  dsimp only [z]
  linear_combination d - (y.2 0 + y.2 1 + y.2 2)*c +
    (y.2 0*y.2 1+y.2 0*y.2 2+y.2 1*y.2 2)*b - y.2 0*y.2 1*y.2 2*a

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
