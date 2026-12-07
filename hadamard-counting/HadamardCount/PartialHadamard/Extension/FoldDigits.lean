/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Even and odd digit sums in `{0, 1, 2, 3}^k`

For `k ≥ 1`, changing one digit by `0 ↔ 1` and `2 ↔ 3` swaps the parity of the digit sum,
so exactly half of the `4^k` words have even digit sum. Step 1 of the proof of Lemma 4.2
uses this count to fold the integral over `[-π, π]^k` onto `𝓕_k`.
-/

public section

namespace HadamardCount.PartialHadamard

open scoped BigOperators

private def flipDigit (x : Fin 4) : Fin 4 :=
  if x = 0 then 1 else if x = 1 then 0 else if x = 2 then 3 else 2

private theorem flipDigit_involutive : Function.Involutive flipDigit := by
  intro x
  fin_cases x <;> decide

private theorem flipDigit_even (s : ℕ) (x : Fin 4) :
    Even (s + (flipDigit x).val) ↔ ¬Even (s + x.val) := by
  fin_cases x <;> simp [flipDigit, Nat.even_iff] <;> omega

private def flipWord {k : ℕ} (i₀ : Fin k) (m : Fin k → Fin 4) : Fin k → Fin 4 :=
  fun i => if i = i₀ then flipDigit (m i) else m i

private theorem flipWord_involutive {k : ℕ} (i₀ : Fin k) :
    Function.Involutive (flipWord i₀) := by
  intro m
  funext i
  by_cases h : i = i₀
  · simpa only [flipWord, h, ite_eq_left rfl, ite_true] using flipDigit_involutive (m i₀)
  · simp [flipWord, h]

private theorem flipWord_even {k : ℕ} (i₀ : Fin k) (m : Fin k → Fin 4) :
    Even (∑ i, ((flipWord i₀ m) i).val) ↔ ¬Even (∑ i, (m i).val) := by
  let s : Finset (Fin k) := Finset.univ
  have ht :
      ∑ i ∈ s.erase i₀, ((flipWord i₀ m) i).val = ∑ i ∈ s.erase i₀, (m i).val := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [flipWord, (Finset.mem_erase.mp hi).1]
  change Even (∑ i ∈ s, ((flipWord i₀ m) i).val) ↔ ¬Even (∑ i ∈ s, (m i).val)
  rw [← Finset.sum_erase_add s _ (show i₀ ∈ s from Finset.mem_univ _),
    ← Finset.sum_erase_add s (fun i => (m i).val) (show i₀ ∈ s from Finset.mem_univ _), ht]
  simpa only [flipWord, ite_eq_left rfl, ite_true] using
    flipDigit_even (∑ i ∈ s.erase i₀, (m i).val) (m i₀)

/-- For `k ≥ 1`, twice the number of words in `{0, 1, 2, 3}^k` with even digit sum is `4^k`. -/
theorem evenDigits_card_times_two {k : ℕ} (i₀ : Fin k) :
    2 * ((Finset.univ : Finset (Fin k → Fin 4)).filter
      (fun m => Even (∑ i, (m i).val))).card = 4^k := by
  classical
  let E : Finset (Fin k → Fin 4) := Finset.univ.filter (fun m => Even (∑ i, (m i).val))
  let O : Finset (Fin k → Fin 4) := Finset.univ.filter (fun m => ¬Even (∑ i, (m i).val))
  have hsame : E.card = O.card := by
    apply Finset.card_bijective (flipWord i₀) (flipWord_involutive i₀).bijective
    intro m
    simp only [E, O, Finset.mem_filter, Finset.mem_univ, true_and, flipWord_even,
      not_not]
  have hsplit : E.card + O.card = 4^k := by
    simpa only [E, O, Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k → Fin 4)))
        (fun m => Even (∑ i, (m i).val)))
  change 2 * E.card = 4^k
  omega

end HadamardCount.PartialHadamard
