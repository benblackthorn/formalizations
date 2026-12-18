module

public import ConductorDescent.Applications.MotionFrame
public import ConductorDescent.Statements.ResidueWords
import ConductorDescent.Applications.MotionDigit
import ConductorDescent.Applications.ExponentDifferences
import ConductorDescent.Applications.VanishingDigits

/-!
# Digit equations for the rows and the directed bins

Each row and every pooled lag has zero moments of degrees one,
two and three. All statements still hold after selecting a
single height or a single displacement.
-/

public section

namespace ConductorDescent.Motion

/-- The vanishing moments in the time coordinates of the frame. -/
structure Moments (U V : Heights) (u v : ResidueWord) (k : ℕ) : Prop where
  first : ∀ f : ℤ → ZMod 5, ∑ i, f (U i) * u i ^ k = 0
  second : ∀ f : ℤ → ZMod 5, ∑ i, f (V i) * v i ^ k = 0
  lags : ∀ f : ℤ → ZMod 5, ∀ t,
    (∑ i, f (difference U t i) * (u i - u (i * t)) ^ k) +
    (∑ i, f (difference V t i) * (v i - v (i * t)) ^ k) = 0

variable {A B : CyclicTime 29 → ℂ} {U V : Heights} {n k : ℕ} {ζ : ℂ}

private theorem digits_on_row (h : Partition 6 (completedRow A) (completed U))
    (hζ : IsPrimitiveRoot ζ (5 ^ (n + 1))) (e : CyclicTime 29 → Fin (5 ^ (n + 1)))
    (he : ∀ i, A i = ζ ^ (e i).val) (hk : k = 1 ∨ k = 2 ∨ k = 3)
    (f : ℤ → ZMod 5) : ∑ i, f (U i) * ((e i).val : ZMod 5) ^ k = 0 := by
  let E (x : Option (CyclicTime 29)) := x.elim 0 (fun i => (e i).val)
  have hg (x) : completedRow A x = ζ ^ E x := by
    cases x with
    | none => exact (pow_zero _).symm
    | some i => exact he i
  have h₀ : k ≠ 0 := by omega
  have hc := h.weighted_digits hζ E hg hk f
  rw [Fintype.sum_option] at hc
  simpa only [E, completed, Option.elim_none, Option.elim_some, Nat.cast_zero,
    zero_pow h₀, mul_zero, zero_add] using hc

theorem Frame.moments (h : Frame A B U V (5 ^ (n + 1)))
    (hζ : IsPrimitiveRoot ζ (5 ^ (n + 1))) (e g : CyclicTime 29 → Fin (5 ^ (n + 1)))
    (he : ∀ i, A i = ζ ^ (e i).val) (hg : ∀ i, B i = ζ ^ (g i).val)
    (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    Moments U V (fun i => (e i).val) (fun i => (g i).val) k := by
  refine ⟨digits_on_row h.rows.1 hζ e he hk, digits_on_row h.rows.2 hζ g hg hk,
    fun f t => ?_⟩
  have h₀ : k ≠ 0 := by omega
  by_cases ht : t = 1
  · simp only [ht, mul_one, sub_self, zero_pow h₀, mul_zero, Finset.sum_const_zero, add_zero]
  let D (r : CyclicTime 29 → Fin (5 ^ (n + 1))) (x : Option (CyclicTime 29)) :=
    x.elim 0 (fun i => (r i).val + 5 ^ (n + 1) - (r (i * t)).val)
  let E := Sum.elim (D e) (D g)
  have hd (x) : correctedList A B t x = ζ ^ E x := by
    rcases x with (_ | i) | (_ | i)
    · exact (pow_zero _).symm
    · change A i * star (A (i * t)) = _
      rw [he, he, ← power_difference hζ]
      rfl
    · exact (pow_zero _).symm
    change B i * star (B (i * t)) = _
    rw [hg, hg, ← power_difference hζ]
    rfl
  have hc := (h.lags t ht).weighted_digits hζ E hd hk f
  have hm : 5 ∣ 5 ^ (n + 1) := dvd_pow_self _ (Nat.succ_ne_zero _)
  simp only [Fintype.sum_sum_type, Fintype.sum_option, corrected, E, D,
    Sum.elim_inl, Sum.elim_inr, completed, Option.elim_none, Option.elim_some, Nat.cast_zero,
    zero_pow h₀, mul_zero, zero_add, cast_difference hm] at hc
  exact hc

end ConductorDescent.Motion
