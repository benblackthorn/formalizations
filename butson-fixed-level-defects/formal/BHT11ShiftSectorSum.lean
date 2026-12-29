module

public import BHT11ShiftFlow
public import BHT11FifthTotals
public import Mathlib.LinearAlgebra.Dimension.Finrank

import BHT11ShiftSlide
import BHT11ShiftZeroRank

public section

attribute [local instance] Butson.ShiftChart.Swap.Graph.All.fivePrime

namespace Butson.ShiftChart

variable {ℓ : ℕ} [Fact ℓ.Prime]

open Butson.PrimeClock (Word)
open Butson.PrimeClock.FifthCount (label word_card total dephase assemble)

theorem sector_sum {ξ : ℂ} (hz : IsPrimitiveRoot ξ ℓ)
    (π : ZMod ℓ → Equiv.Perm (ZMod ℓ)) (D : ZMod ℓ → (ZMod ℓ) →
    (ZMod ℓ)) (S : Set (ZMod ℓ)ˣ) (hS : 1 ∈ S) (τ : ZMod ℓ) :
    (∑ h : ZMod ℓ, Module.finrank ℂ (sector ξ π D S h 0)) =
      (∑ h : ZMod ℓ, Module.finrank ℂ (sector ξ π D S h τ)) +
        (if τ = 0 then 0 else ℓ^2) := by
  let bonus : ℕ := if τ = 0 then 0 else ℓ^2
  have at_h (h : ZMod ℓ) : Module.finrank ℂ (sector ξ π D S h 0) =
      Module.finrank ℂ (sector ξ π D S h τ) + (if h = 0 then bonus else 0) := by
    by_cases hh : h = 0
    · subst h
      rw [zero_rank hz π D S hS 0, zero_rank hz π D S hS τ]
      by_cases ht : τ = 0 <;> simp [bonus, ht]
    · rw [ite_eq_right hh, add_zero]
      exact (shiftEquiv hz π D S hh τ).finrank_eq
  calc
    _ = ∑ h : ZMod ℓ, (Module.finrank ℂ (sector ξ π D S h τ) +
        (if h = 0 then bonus else 0)) :=
      Finset.sum_congr rfl (fun h _ => at_h h)
    _ = _ := by simp [Finset.sum_add_distrib, bonus]

theorem total_zero (m : ZMod ℓ → ℕ) : total 0 m = m 0 := by
  have hz (a b : Word ℓ 0) : label a b = 0 := by simp [label]
  simp only [total, hz, Finset.sum_const, Finset.card_univ, word_card, pow_zero, one_smul]

/- The label in total is -∑ aᵢ bᵢ. These are sector sums and their
   arithmetic deductions, not a physical tangent or gauge comparison. -/
theorem sector_totals {ξ : ℂ} (hz : IsPrimitiveRoot ξ 5)
    (π : F → Equiv.Perm F) (D : F → F → F) (r : ℕ)
    (e0 : (∑ h : F, Module.finrank ℂ (sector ξ π D ({1} : Set Fˣ) h 0)) = 113)
    (j0 : (∑ h : F, Module.finrank ℂ (sector ξ π D (Set.univ : Set Fˣ) h 0)) = 89) :
    let E := fun τ : F => ∑ h : F, Module.finrank ℂ (sector ξ π D ({1} : Set Fˣ) h τ)
    let J := fun τ : F => ∑ h : F, Module.finrank ℂ (sector ξ π D (Set.univ : Set Fˣ) h τ)
    total r E = 93 * (5 ^ r) ^ 2 + 20 * 5 ^ r ∧
    total r J = 69 * (5 ^ r) ^ 2 + 20 * 5 ^ r ∧
    dephase r (total r E) = 93 * (5 ^ r) ^ 2 - 30 * 5 ^ r + 1 ∧
    dephase r (total r J) = 69 * (5 ^ r) ^ 2 - 30 * 5 ^ r + 1 ∧
    dephase r (total r E) - dephase r (total r J) = 24 * (5 ^ r) ^ 2 := by
  intro E J
  refine assemble r E J e0 j0 ?_ ?_
  · intro τ ht
    have h := sector_sum hz π D ({1} : Set Fˣ) (by simp) τ
    rw [e0, ite_eq_right ht] at h
    change 113 = E τ + 25 at h
    exact Nat.add_right_cancel (show E τ + 25 = 88 + 25 from h.symm)
  · intro τ ht
    have h := sector_sum hz π D (Set.univ : Set Fˣ) (Set.mem_univ _) τ
    rw [j0, ite_eq_right ht] at h
    change 89 = J τ + 25 at h
    exact Nat.add_right_cancel (show J τ + 25 = 64 + 25 from h.symm)

end Butson.ShiftChart
