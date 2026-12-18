module

public import ConductorDescent.Applications.MotionFrame
import ConductorDescent.Applications.MotionMass

/-!
# Divisible inventories for an integer motion

Each nonzero height on one row, and each pooled nonzero
displacement at a fixed lag, occurs a multiple of five times.
The same tests work modulo any integer. Modulus zero records
the heights themselves.
-/

public section

namespace ConductorDescent.Motion

/-- The count tests, allowing simultaneous aggregation of residue classes. -/
structure Counts (m : ℤ) (U V : Heights) : Prop where
  first : ∀ f : ℤ → ℕ, f 0 = 0 → 5 ∣ ∑ i, f (U i % m)
  second : ∀ f : ℤ → ℕ, f 0 = 0 → 5 ∣ ∑ i, f (V i % m)
  lags : ∀ f : ℤ → ℕ, f 0 = 0 → ∀ t,
    5 ∣ (∑ i, f (difference U t i % m)) + ∑ i, f (difference V t i % m)

variable {A B : CyclicTime 29 → ℂ} {U V : Heights} {q : ℕ}

private theorem row_count (h : Partition 6 (completedRow A) (completed U))
    (m : ℤ) (f : ℤ → ℕ) (hf : f 0 = 0) : 5 ∣ ∑ i, f (U i % m) := by
  have hc := h.mass (fun x => f (x % m))
  rw [Fintype.sum_option] at hc
  simpa only [completed, Option.elim_none, Option.elim_some, Int.zero_emod,
    hf, zero_add] using hc

theorem Frame.counts (h : Frame A B U V q) (m : ℤ) : Counts m U V := by
  refine ⟨row_count h.rows.1 m, row_count h.rows.2 m, fun f hf t => ?_⟩
  by_cases ht : t = 1
  · simp only [ht, difference, mul_one, sub_self, Int.zero_emod, hf, Finset.sum_const_zero,
      add_zero, dvd_zero]
  have hc := (h.lags t ht).mass (fun x => f (x % m))
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option] at hc
  simpa only [corrected, Sum.elim_inl, Sum.elim_inr, completed, Option.elim_none,
    Option.elim_some, Int.zero_emod, hf, zero_add] using hc

private theorem has_zero (h : ∀ f : ℤ → ℕ, f 0 = 0 → 5 ∣ ∑ i, f (U i % 0)) :
    ∃ i, U i = 0 := by
  by_contra! hn
  have hx := h (fun x => if x = 0 then 0 else 1) (by simp)
  simp only [Int.emod_zero, ite_eq_right (hn _), Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one] at hx
  have he : Fintype.card (CyclicTime 29) = 29 := ZMod.card 29
  rw [he] at hx
  exact (by decide : ¬5 ∣ (29 : ℕ)) hx

theorem Counts.marks (h : Counts 0 U V) : (∃ i, U i = 0) ∧ (∃ i, V i = 0) :=
  ⟨has_zero h.first, has_zero h.second⟩

end ConductorDescent.Motion
