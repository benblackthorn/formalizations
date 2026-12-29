module

public import BHPrimeFiveFact

public import BHT11ClockLane
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset

public section


attribute [local instance] Butson.ShiftChart.Swap.Graph.All.fivePrime

/- Actual ordered Fourier labels, including the empty word. -/
namespace Butson.PrimeClock.FifthCount

variable {ℓ : ℕ} [Fact ℓ.Prime]

variable {r : ℕ}

/-- Negative dot product of a pair of prime-field frequency words. -/
@[expose] def label (a b : Word ℓ r) : ZMod ℓ := -(∑ i, a i * b i)

/-- Number of second words giving a prescribed label for one fixed first word. -/
@[expose] def row (a : Word ℓ r) (τ : ZMod ℓ) : ℕ :=
  ∑ b : Word ℓ r, if label a b = τ then 1 else 0

/-- Number of pairs of prime-field words giving a prescribed negative dot product. -/
@[expose] def multiplicity (r : ℕ) (τ : ZMod ℓ) : ℕ :=
  ∑ a : Word ℓ r, row a τ

theorem word_card (r : ℕ) : Fintype.card (Word ℓ r) = ℓ ^ r := by
  change Fintype.card (Fin r → ZMod ℓ) = ℓ ^ r
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

private theorem transport (a : Word ℓ r) (ha : a ≠ 0) (τ σ : ZMod ℓ) :
    row a τ = row a σ := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra h
    apply ha
    funext i
    change a i = 0
    by_contra h'
    exact h ⟨i, h'⟩
  let d : Word ℓ r := fun j => if j = i then (a i)⁻¹ * (τ - σ) else 0
  have hd : ∑ j, a j * d j = τ - σ := by
    rw [Finset.sum_eq_single i]
    · simp only [d, ite_eq_left rfl, ← mul_assoc, mul_inv_cancel₀ hi, one_mul]
    · intro j _ hji
      simp [d, hji]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  let e : Word ℓ r ≃ Word ℓ r :=
    { toFun := fun b => b + d
      invFun := fun b => b - d
      left_inv := fun b => add_sub_cancel_right b d
      right_inv := fun b => sub_add_cancel b d }
  have move (b : Word ℓ r) : label a (e b) = label a b - τ + σ := by
    change -(∑ j, a j * (b j + d j)) = -(∑ j, a j * b j) - τ + σ
    simp only [mul_add, Finset.sum_add_distrib, hd]
    ring
  unfold row
  rw [← e.sum_comp (fun b => if label a b = σ then (1 : ℕ) else 0)]
  apply Finset.sum_congr rfl
  intro b _
  have hit : label a (e b) = σ ↔ label a b = τ := by
    rw [move]
    constructor
    · intro h
      apply sub_eq_zero.mp
      exact add_right_cancel (show label a b - τ + σ = 0 + σ by rw [zero_add]; exact h)
    · intro h
      rw [h, sub_self, zero_add]
  simp only [hit]

private theorem uniform (a : Word ℓ r) (ha : a ≠ 0) (τ : ZMod ℓ) :
    ℓ * row a τ = ℓ ^ r := by
  calc
    _ = ∑ _σ : ZMod ℓ, row a τ := by simp [ZMod.card]
    _ = ∑ σ : ZMod ℓ, row a σ :=
      Finset.sum_congr rfl (fun σ _ => transport a ha τ σ)
    _ = _ := by
      unfold row
      rw [Finset.sum_comm]
      simp

theorem counted (r : ℕ) (τ : ZMod ℓ) :
    ℓ * multiplicity r τ + ℓ ^ r =
      (ℓ ^ r) ^ 2 + (if τ = 0 then ℓ * ℓ ^ r else 0) := by
  let t := (ℓ : ℕ) ^ r
  let bonus := if τ = 0 then ℓ * t else 0
  have h (a : Word ℓ r) :
      ℓ * row a τ + (if a = 0 then t else 0) =
        t + (if a = 0 then bonus else 0) := by
    by_cases ha : a = 0
    · subst a
      by_cases ht : τ = 0
      · simp [row, label, ht, t, bonus, add_comm]
      · simp [row, label, ht, Ne.symm ht, t, bonus]
    · rw [ite_eq_right ha, ite_eq_right ha, uniform a ha τ]
  have hs :
      (∑ a : Word ℓ r, (ℓ * row a τ + (if a = 0 then t else 0))) =
        ∑ a : Word ℓ r, (t + (if a = 0 then bonus else 0)) :=
    Finset.sum_congr rfl (fun a _ => h a)
  simpa [Finset.sum_add_distrib, ← Finset.mul_sum, multiplicity, t, bonus,
    word_card, pow_two] using hs

theorem fibre_counts (r : ℕ) :
    5 * multiplicity (ℓ := 5) r 0 = (5 ^ r) ^ 2 + 4 * 5 ^ r ∧
    ∀ τ : ZMod 5, τ ≠ 0 → 5 * multiplicity r τ + 5 ^ r = (5 ^ r) ^ 2 := by
  constructor
  · have h := counted (ℓ := 5) r 0
    rw [ite_eq_left rfl] at h
    exact Nat.add_right_cancel (show 5 * multiplicity (ℓ := 5) r 0 + 5 ^ r =
      ((5 ^ r) ^ 2 + 4 * 5 ^ r) + 5 ^ r from h.trans (by ring))
  · intro τ ht
    simpa only [ite_eq_right ht, add_zero] using counted r τ

end Butson.PrimeClock.FifthCount
