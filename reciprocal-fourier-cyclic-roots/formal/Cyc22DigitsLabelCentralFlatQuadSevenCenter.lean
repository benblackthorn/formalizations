module

public import Cyc22DigitsLabelCentralFlatQuadSevenPositive
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold
  renaming undo_cube → cube_recover

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

open Unwind

variable {s t : Tile} {K L A B : Keys} {a d x w : F}

/-- Nonvanishing of the set cardinality in the field. -/
abbrev HasSize (K : Keys) := (K.card : F) ≠ 0

/-- Residue sum divided by the field cardinality of the set. -/
abbrev mid :=
  @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.centreKey

/-- Power sum of displacements from the residue mean. -/
abbrev turn (K : Keys) (n : ℕ) : F := ∑ u ∈ K, (u - mid K)^n

/-- A covariant of weight one: prefer the difference of means,
then either centered cubic. It is allowed to vanish. -/
abbrev axis (K L : Keys) : F :=
  if mid L - mid K ≠ 0 then mid L - mid K
  else if turn K 3 ≠ 0 then (turn K 3)^7 else (turn L 3)^7

theorem move_sum {M : Type} [AddCommMonoid M] (f : F → M)
    (x : F) (ha : a ≠ 0) (K : Keys) :
    (∑ u ∈ changeKeys x a K, f u) = ∑ u ∈ K, f (changeKey x a u) :=
  Finset.sum_image (change_inj x ha).injOn

theorem move_mid (x : F) (ha : a ≠ 0) (hk : HasSize K) :
    mid (changeKeys x a K) = x + a * mid K := by
  unfold mid centreKey
  rw [moved_card x ha,move_sum (fun i => i) x ha]
  simp only [changeKey,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  rw [← Finset.mul_sum K (fun i => i) a]
  rw [add_div,mul_comm (K.card : F) x,mul_div_cancel_right₀ _ hk,mul_div_assoc]

theorem move_turn (x : F) (ha : a ≠ 0) (hk : HasSize K) (n : ℕ) :
    turn (changeKeys x a K) n = a^n * turn K n := by
  unfold turn
  rw [move_mid x ha hk,move_sum (fun u => (u - (x+a*mid K))^n) x ha,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [changeKey,add_sub_add_left_eq_sub,← mul_sub,mul_pow]

theorem move_axis (x : F) (ha : a ≠ 0) (hk : HasSize K) (hl : HasSize L) :
    axis (changeKeys x a K) (changeKeys x a L) = a * axis K L := by
  unfold axis
  rw [move_mid x ha hk,move_mid x ha hl,add_sub_add_left_eq_sub,← mul_sub,
    move_turn x ha hk,move_turn x ha hl]
  by_cases he : mid L - mid K ≠ 0
  · rw [ite_eq_left (mul_ne_zero ha he),ite_eq_left he]
  rw [ite_eq_right he,ite_eq_right (show ¬ a * (mid L - mid K) ≠ 0 by
    rw [not_ne_iff.mp he,mul_zero]; exact not_not.mpr rfl)]
  by_cases hc : turn K 3 ≠ 0
  · rw [ite_eq_left (mul_ne_zero (pow_ne_zero _ ha) hc),ite_eq_left hc,mul_pow,cube_recover]
  rw [ite_eq_right hc,ite_eq_right (show ¬ a^3 * turn K 3 ≠ 0 by
    rw [not_ne_iff.mp hc,mul_zero]; exact not_not.mpr rfl),mul_pow,cube_recover]

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
