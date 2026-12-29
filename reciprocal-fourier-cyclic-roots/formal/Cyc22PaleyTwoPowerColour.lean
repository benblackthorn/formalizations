module

public import Cyc22PaleyTwoSlots
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase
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

theorem powers_at_one {P : Keys} (hc : P.card = 5) (hn : 0 ∉ P) (ho : 1 ∈ P)
    (h₁ : unsignedPower P 1 = 0) (h₂ : unsignedPower P 2 = 0) :
    P = colour false := by
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [colour_card,hc])
  intro x hx
  by_cases h : x = 1
  · rw [h]; decide
  have he : x ∈ P.erase 1 := Finset.mem_erase.mpr ⟨h,hx⟩
  have ht (a : F) (ha : a ∈ P.erase 1) : a ∈ interiorNine :=
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1,Finset.mem_erase.mpr
      ⟨fun e => hn (e ▸ (Finset.mem_erase.mp ha).2),Finset.mem_univ _⟩⟩
  have hk : ((P.erase 1).erase x).card = 3 := by
    rw [Finset.card_erase_of_mem he,Finset.card_erase_of_mem ho,hc]
  obtain ⟨y,z,w,hyz,hyw,hzw,hw⟩ := Finset.card_eq_three.mp hk
  have hv (i : F) (hi : i ∈ ({y,z,w} : Keys)) :
      i ∈ interiorNine ∧ x ≠ i := by
    rw [← hw] at hi
    obtain ⟨ha,hb⟩ := Finset.mem_erase.mp hi
    exact ⟨ht i hb,ha.symm⟩
  obtain ⟨hy,hxy⟩ := hv y (by simp)
  obtain ⟨hz,hxz⟩ := hv z (by simp)
  obtain ⟨hw',hxw⟩ := hv w (by simp)
  have iy : y ∉ ({z,w} : Keys) := by simp [hyz,hyw]
  have iz : z ∉ ({w} : Keys) := by simp [hzw]
  rw [unsignedPower,← Finset.add_sum_erase _ _ ho,← Finset.add_sum_erase _ _ he,hw,
    Finset.sum_insert iy,Finset.sum_insert iz,Finset.sum_singleton] at h₁ h₂
  simp only [pow_one,one_pow] at h₁ h₂
  exact four_slots (ht x he) hy hz hw' hxy hxz hxw hyz hyw hzw h₁ h₂

theorem zero_powers_read {P N : Keys} (a : OneHole P N 0)
    (h₁ : wordPower P N 1 = 0) (h₂ : wordPower P N 2 = 0) :
    unsignedPower P 1 = 0 ∧ unsignedPower P 2 = 0 := by
  have hn : (2 : F) ≠ 0 := by decide
  rw [wordPower_read a 0 (by decide)] at h₁
  rw [wordPower_read a 1 (by decide)] at h₂
  exact ⟨(mul_eq_zero.mp h₁).resolve_left hn,(mul_eq_zero.mp h₂).resolve_left hn⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
