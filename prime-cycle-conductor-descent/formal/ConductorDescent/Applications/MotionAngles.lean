module

public import ConductorDescent.Applications.IntegerMotion
public import ConductorDescent.Applications.CenteredDigits
public import ConductorDescent.Applications.PhaseLabels
import ConductorDescent.Applications.RatioOrder

/-!
# Integral angular velocities

In a row of conductor 125, some fifth power has order 25.
The corresponding height stays nonzero modulo five after
division by the common factor.
-/

public section

namespace ConductorDescent.Motion

/-- A common angular speed times a bounded integer height at each site. -/
structure Rates (A : CyclicTime 29 → ℂ) (U : Heights) (M : ℕ)
    (h : ℂ → ℝ) (w : ℝ) : Prop where
  speed : ∀ i, h (A i ^ 5) = U i * w
  bound : ∀ i, |U i| ≤ M
  active : Active U

variable {A : CyclicTime 29 → ℂ} {ζ : ℂ} {d : ℕ} {h : ℂ → ℝ}

theorem nonzero_rate (hζ : IsPrimitiveRoot ζ 25) (hd : 0 < d) (hl : d < 25) :
    (factor d : ℝ) * ζ.arg ≠ 0 := by
  have ha : ζ.arg ≠ 0 := by
    intro he
    have ht := turn_arg (Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (by decide))
    rw [he, turn_zero] at ht
    exact hζ.ne_one (by decide) ht.symm
  have hn : factor d ≠ 0 := by
    have hf := (digit_shape hd hl (by decide : 0 < 25)).1
    omega
  exact mul_ne_zero (by exact_mod_cast hn) ha

private theorem active_digit (hζ : IsPrimitiveRoot ζ 25) (hc : rowConductor A = 125)
    {e : CyclicTime 29 → ℕ} (he : ∀ i, ζ ^ e i = A i ^ 5) : ∃ i, ¬5 ∣ e i := by
  by_contra! ha
  have hw : IsRow 25 A := by
    intro i
    obtain ⟨n, hn⟩ := ha i
    change A i ^ (5 * 5) = 1
    rw [pow_mul, ← he, hn, Nat.mul_comm 5 n, ← pow_mul, Nat.mul_assoc,
      show (5 : ℕ) * 5 = 25 by decide]
    exact (hζ.pow_eq_one_iff_dvd _).mpr (dvd_mul_left _ _)
  have hd := conductor_dvd_alphabet hw
  rw [hc] at hd
  exact (by decide : ¬125 ∣ (25 : ℕ)) hd

theorem rates (hζ : IsPrimitiveRoot ζ 25) (hc : rowConductor A = 125)
    (hd : 0 < d) (hl : d < 25)
    (he : ∀ x ∈ labels A, ∃ i < 25, ζ ^ i = x ∧
      h x = (Dilation.center 25 (i * d) : ℝ) * ζ.arg) :
    ∃ U, Rates A U (12 / factor d) h ((factor d : ℝ) * ζ.arg) := by
  choose e ha hb hh using fun i => he (A i ^ 5) (label_mem A i)
  have ht (i) := digit_shape hd hl (ha i)
  refine ⟨fun i => height d (e i), fun i => ?_, fun i => (ht i).2.2.1, ?_⟩
  · rw [hh, ← (ht i).2.1, Int.cast_mul, Int.cast_natCast, mul_assoc, mul_left_comm]
  obtain ⟨i, hi⟩ := active_digit hζ hc hb
  exact ⟨i, (ht i).2.2.2 hi⟩

end ConductorDescent.Motion
