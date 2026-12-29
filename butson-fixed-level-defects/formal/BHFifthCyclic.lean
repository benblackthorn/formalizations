module

public import BHFifthStatement

import BHFifthLetters
import BHFifthTrace
import BHP12ModelOptimizer
import BHP12OrdinarySizes
import BHP12ClockCyclic

/-! The ten rotations, their fixed letters and the three exact cycle counts. -/

public section

namespace Butson.Fifth

open DirectionLaw.Exceptional DirectionLaw.Exceptional.Words DirectionLaw.Exceptional.Words.Sync
open DirectionLaw.Optimizer DirectionLaw.Optimizer.Monomial DirectionLaw.Exceptional.PowerTrace
open Clocks Function

private theorem unit_turn : turn Quintic.J = T := by rw [literal, exceptional_turn]

private theorem hits_five : hits (T^[5]) = 305 := by
  have eq := repeated ShiftChart.BaseComparison.exceptional 5
  rw [exceptional_turn, exceptional_word] at eq
  change oldRun (ones 5) = T^[5] at eq
  have once : (record (ones 5)).body = Isolation.stock := by
    apply box_ext
    decide
  have wt : ∀ j, score (Isolation.stock j) = 36 := by decide
  rw [← eq, hit_count, ite_eq_left (by decide), once]
  simp only [wt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private theorem hits_other (i : Fin 10) (hi : i.val ≠ 0) (hk : i.val ≠ 5) :
    hits (T^[i.val]) = 25 := by
  have move : ∀ j : Fin 10, j.val ≠ 0 → j.val ≠ 5 →
      (record (ones j.val)).travel ≠ 0 := by decide
  have eq := repeated ShiftChart.BaseComparison.exceptional i.val
  rw [exceptional_turn, exceptional_word] at eq
  change oldRun (ones i.val) = T^[i.val] at eq
  rw [← eq, hit_count, ite_eq_right (move i hi hk)]

/-- Fixed modes of every positive or zero rotation of the exceptional seed. -/
theorem rotations (n : ℕ) :
    hits ((turn Quintic.J)^[n]) = if 10 ∣ n then 625 else if 5 ∣ n then 305 else 25 := by
  have e : T^[n % 10] = T^[n] :=
    funext fun x => (show IsPeriodicPt T 10 x from ten x).iterate_mod_apply n
  rw [unit_turn, ← e]
  split
  next h =>
    rw [Nat.mod_eq_zero_of_dvd h]
    exact (peak id).2.mpr rfl
  next h =>
    split
    next k => rw [show n % 10 = 5 by omega, hits_five]
    next k => exact hits_other ⟨n%10, by omega⟩ (by simp; omega) (by simp; omega)

private noncomputable def fixed (n : ℕ) : Finset Address :=
  Finset.univ.filter fun z : Address => (turn Quintic.J)^[n] z = z

private theorem fixed_iff (n : ℕ) (x : Address) :
    x ∈ fixed n ↔ minimalPeriod (turn Quintic.J) x ∣ n := by
  rw [← isPeriodicPt_iff_minimalPeriod_dvd]
  exact (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x)))

private theorem dividing (x : Address) : minimalPeriod (turn Quintic.J) x ∣ 10 := by
  rw [unit_turn]
  exact (show IsPeriodicPt T 10 x from ten x).minimalPeriod_dvd

private theorem lengths (x : Address) :
    minimalPeriod (turn Quintic.J) x ∈ ({1,5,10} : Set ℕ) := by
  have sub : fixed 1 ⊆ fixed 2 := fun z hz => (fixed_iff 2 z).2
    (dvd_trans ((fixed_iff 1 z).1 hz) (by decide))
  have eq : fixed 1 = fixed 2 := by
    apply Finset.eq_of_subset_of_card_le sub
    change hits ((turn Quintic.J)^[2]) ≤ hits ((turn Quintic.J)^[1])
    rw [rotations, rotations]
    decide
  have h := dividing x
  have small : ∀ i : Fin 11, i.val ∣ 10 → i.val = 1 ∨ i.val = 2 ∨
      i.val = 5 ∨ i.val = 10 := by decide
  have hs := small ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h)⟩ h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hs with t | t | t | t
  · exact Or.inl t
  · have hm := (fixed_iff 2 x).2 (t ▸ dvd_refl _)
    rw [← eq, fixed_iff] at hm
    exact Or.inl (Nat.eq_one_of_dvd_one hm)
  · exact Or.inr (Or.inl t)
  · exact Or.inr (Or.inr t)


private theorem mode_count (i : ℕ) :
    periodCount i =
      (Finset.univ.filter (fun z : Address => minimalPeriod (turn Quintic.J) z = i)).card := by
  rw [periodCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The complete cycle histogram, with no exceptional period-two orbit. -/
theorem cyclic_profile : CyclicProfile := by
  have one : (fixed 1).card = 25 := by
    change hits ((turn Quintic.J)^[1]) = 25
    rw [rotations]
    decide
  have five : (fixed 5).card = 305 := by
    change hits ((turn Quintic.J)^[5]) = 305
    rw [rotations]
    decide
  have h1 : periodCount 1 = 25 := by
    rw [mode_count, ← one]
    apply congrArg Finset.card
    ext x
    simp [fixed_iff]
  have h5 : periodCount 5 + periodCount 1 = (fixed 5).card := by
    rw [mode_count, mode_count]
    have subsets : ∀ z, z ∈ fixed 5 ↔ minimalPeriod (turn Quintic.J) z = 5 ∨
        minimalPeriod (turn Quintic.J) z = 1 := by
      intro z
      rw [fixed_iff]
      have k := lengths z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at k
      rcases k with e | e | e <;> rw [e] <;> decide
    rw [← Finset.card_union_of_disjoint]
    · apply congrArg Finset.card
      ext x
      simp [subsets, Finset.mem_union]
    · rw [Finset.disjoint_left]
      intro x hx hy
      exact (by decide : (5 : ℕ) ≠ 1) ((Finset.mem_filter.mp hx).2.symm.trans
        (Finset.mem_filter.mp hy).2)
  have h10 : periodCount 10 + (fixed 5).card = 625 := by
    rw [mode_count]
    have full : (Finset.univ : Finset Address).card = 625 := by
      simp [Address, ZMod.card]
    rw [← full, ← Finset.card_union_of_disjoint]
    · apply congrArg Finset.card
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, fixed_iff,
        iff_true]
      have k := lengths x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at k
      rcases k with e | e | e <;> rw [e] <;> decide
    · rw [Finset.disjoint_left]
      intro x hx hy
      rw [fixed_iff, (Finset.mem_filter.mp hx).2] at hy
      exact (by decide : ¬10 ∣ 5) hy
  exact ⟨h1, by omega, by omega, lengths, rotations⟩


private noncomputable def rotationsEquiv : Fin 10 ≃ ↥(powers Quintic.J) := by
  classical
  let f : Fin 10 → ↥(powers Quintic.J) := fun i =>
    ⟨(turn Quintic.J)^[i.val], i.val, rfl⟩
  letI := Fintype.ofFinite ↥(powers Quintic.J)
  refine Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card _).2 ⟨?_,?_⟩)
  · rintro ⟨_, n, rfl⟩
    obtain ⟨i, hi⟩ := Cyclic.covers n
    refine ⟨i, Subtype.ext ?_⟩
    change (turn Quintic.J)^[i.val] = (turn Quintic.J)^[n]
    rw [unit_turn]
    exact hi.symm
  · rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    change 10 = cyclic Quintic.J
    rw [literal, exceptional_orders.1]

/-- Evaluate a fixed-point sum using any nonredundant representation of its elements. -/
theorem through {α : Type} [Fintype α] {S : Set (Address → Address)} (e : α ≃ ↥S)
    (r : ℕ) : mass S r = ∑ a, (hits (e a).val : ℝ) ^ r := by
  let _ := Fintype.ofFinite ↥S
  exact (Equiv.sum_comp e (fun f => (hits f.val : ℝ) ^ r)).symm

/-- The cyclic mean includes the identity and the fifth power exactly once each. -/
theorem real_moment (r : ℕ) :
    Quintic.R Quintic.J r = (625 ^ r + 305 ^ r + 8 * 25 ^ r) / 10 := by
  have order : cyclic Quintic.J = 10 := by rw [literal, exceptional_orders.1]
  rw [(traces _ _).1, order, through rotationsEquiv]
  change ((∑ i : Fin 10, (hits ((turn Quintic.J)^[i.val]) : ℝ) ^ r) / (↑(10 : ℕ))) = _
  simp only [rotations, Fin.sum_univ_succ]
  norm_num
  ring

end Butson.Fifth
