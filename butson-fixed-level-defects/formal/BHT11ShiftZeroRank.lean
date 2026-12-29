module

public import BHT11ShiftFrame
public import Mathlib.LinearAlgebra.Dimension.Finrank

import BHT11ShiftStrands
import Mathlib.LinearAlgebra.Dimension.Constructions

public section

/- Each k carries ℓ−1 moving modes and, only at τ=0,
   ℓ independent values in the stationary mode. -/
noncomputable section

namespace Butson.ShiftChart

variable {ℓ : ℕ} [Fact ℓ.Prime]

variable {ξ : ℂ}

theorem strand_rank (hz : IsPrimitiveRoot ξ ℓ) (S : Set (ZMod ℓ)ˣ) (hS : 1 ∈ S)
    (τ m : ZMod ℓ) : Module.finrank ℂ (strand ξ S τ m) =
      if m = 0 then (if τ = 0 then ℓ else 0) else 1 := by
  by_cases hm : m = 0
  · subst m
    rw [ite_eq_left rfl]
    by_cases ht : τ = 0
    · subst τ
      rw [ite_eq_left rfl, (idle ξ S).finrank_eq, Module.finrank_fintype_fun_eq_card]
      exact ZMod.card ℓ
    · rw [ite_eq_right ht, (vacant hz S hS τ ht).finrank_eq, Module.finrank_fintype_fun_eq_card]
      simp
  · rw [ite_eq_right hm, (moving hz S hS τ m hm).finrank_eq, Module.finrank_fintype_fun_eq_card]
    simp

theorem clock_rank (hz : IsPrimitiveRoot ξ ℓ) (S : Set (ZMod ℓ)ˣ) (hS : 1 ∈ S)
    (τ : ZMod ℓ) :
    Module.finrank ℂ (clockSector ξ S τ) = if τ = 0 then (ℓ-1) + ℓ else ℓ-1 := by
  rw [← (strandEquiv hz S τ).finrank_eq, Module.finrank_pi_fintype]
  have e (m : ZMod ℓ) :
      Module.finrank ℂ (strand ξ S τ m) + (if m = 0 then 1 else 0) =
      1 + (if m = 0 then (if τ = 0 then ℓ else 0) else 0) := by
    rw [strand_rank hz S hS τ m]
    by_cases hm : m = 0 <;> simp [hm, Nat.add_comm]
  have n := Finset.sum_congr (rfl : (Finset.univ : Finset (ZMod ℓ)) = Finset.univ)
    (fun m _ => e m)
  have card : Fintype.card (ZMod ℓ) = ℓ := ZMod.card ℓ
  have count : (∑ m : ZMod ℓ, Module.finrank ℂ (strand ξ S τ m)) + 1 =
      ℓ + (if τ = 0 then ℓ else 0) := by
    simpa [Finset.sum_add_distrib, card] using n
  have correction : (ℓ : ℕ) + (if τ = 0 then ℓ else 0) =
      (if τ = 0 then (ℓ-1) + ℓ else ℓ-1) + 1 := by
    have hp : 0 < ℓ := Nat.pos_of_ne_zero (NeZero.ne ℓ)
    by_cases ht : τ = 0 <;> simp [ht] <;> omega
  exact Nat.add_right_cancel (count.trans correction)

theorem zero_rank (hz : IsPrimitiveRoot ξ ℓ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ))
    (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ)) (S : Set (ZMod ℓ)ˣ) (hS : 1 ∈ S) (τ : ZMod ℓ) :
    Module.finrank ℂ (sector ξ π D S 0 τ) = if τ = 0 then ℓ*(ℓ-1) + ℓ^2 else ℓ*(ℓ-1) := by
  rw [(zeroEquiv ξ π D S τ).finrank_eq, Module.finrank_pi_fintype]
  have card : Fintype.card (ZMod ℓ) = ℓ := ZMod.card ℓ
  by_cases ht : τ = 0 <;> simp [clock_rank hz S hS, ht, card, mul_add, sq]

end Butson.ShiftChart
