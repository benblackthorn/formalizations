module

public import ConductorDescent.Census24.PositiveTranslate
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Orthogonality to the corrected counts

The time-independent part vanishes against a vector with zero
column sum. At each fixed time, the remaining part is constant
on digit classes modulo five. Averaging along those classes
therefore removes it as well.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

/-- The product group of time and digit. -/
abbrev Plane := ZMod 4 × Digit 5

/-- Vanishing sums in time and in each digit class. -/
@[expose]
def Balanced (w : Plane → ℤ) : Prop :=
  (∀ i d, ∑ j : ZMod 4, w (i+j,d) = 0) ∧
    (∀ i d, ∑ k : Digit 5, w (i,d+5*k) = 0)

variable {F G : Frame 5 4} {w : Plane → ℤ}

theorem Balanced.auto (hw : Balanced w) : Balanced (auto w) := by
  constructor
  · intro i d
    simp only [Positive.auto]
    rw [sum_comm]
    refine sum_eq_zero fun ⟨j,e⟩ _ => ?_
    change ∑ k : ZMod 4, w (j+(i+k),e+d) * w (j,e) = 0
    simp only [← add_assoc, ← sum_mul, hw.1, zero_mul]
  intro i d
  simp only [Positive.auto]
  rw [sum_comm]
  refine sum_eq_zero fun ⟨j,e⟩ _ => ?_
  change ∑ k : Digit 5, w (j+i,e+(d+5*k)) * w (j,e) = 0
  simp only [← add_assoc, ← sum_mul, hw.2, zero_mul]

private theorem cancel (g : Digit 5 → ℤ) (hg : ∀ d k, g (d+5*k) = g d)
    (hw : Balanced w) (j : ZMod 4) :
    ∑ d, g d * w (j,d) = 0 := by
  have h (k : Digit 5) :
      ∑ d, g d * w (j,d) = ∑ d, g d * w (j,d+5*k) := by
    rw [← Equiv.sum_comp (Equiv.addRight (5*k))]
    exact sum_congr rfl fun d _ => congrArg (· * w (j,d+5*k)) (hg d k)
  have hh : ∑ _ : Digit 5, ∑ d, g d * w (j,d) = 0 := by
    rw [sum_congr rfl (fun k _ => h k), sum_comm]
    simp only [← mul_sum, hw.2, mul_zero, sum_const_zero]
  simpa [Digit] using hh

theorem residual (h : Linked F G) (hw : Balanced w) :
    ∑ j, ∑ d, (charge F j d+charge G j d)*w (j,d) = 0 := by
  let u := fun j d => charge F j d+charge G j d
  have he (j : ZMod 4) (d k : Digit 5) : u j (d+5*k) - u 0 (d+5*k) = u j d - u 0 d := by
    have hk : 5*(d+5*k) = 5*d := by
      rw [mul_add, ← mul_assoc, show (5:Digit 5)*5 = 0 by decide, zero_mul, add_zero]
    have := h j 0 (d+5*k) d hk
    unfold u
    omega
  have hc (j : ZMod 4) : ∑ d, u j d*w (j,d) = ∑ d, u 0 d*w (j,d) := by
    have hh := cancel (fun d => u j d-u 0 d) (he j) hw j
    rwa [sum_congr rfl (fun d _ => sub_mul (u j d) (u 0 d) (w (j,d))),
      sum_sub_distrib, sub_eq_zero] at hh
  change ∑ j, ∑ d, u j d * w (j,d) = 0
  rw [sum_congr rfl (fun j _ => hc j), sum_comm]
  refine sum_eq_zero fun d _ => ?_
  rw [← mul_sum, show ∑ j, w (j,d) = 0 by simpa only [zero_add] using hw.1 0 d, mul_zero]

end ConductorDescent.Pentagon.Positive
