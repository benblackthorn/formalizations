module

public import ConductorDescent.Applications.PentagonLags
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A sum of squares on a finite abelian group

Translate a test function through the group and record its
pairings with a row. Their sum of squares is the pairing of
the two autocorrelations.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

variable {T : Type} [AddCommGroup T] [Fintype T]

/-- Autocorrelation of a real integer vector on a finite group. -/
@[expose]
def auto (w : T → ℤ) (u : T) := ∑ s, w (s+u) * w s

/-- Pairings with the translates of a test function. -/
def scan (q w : T → ℤ) (s : T) := ∑ t, q t * w (s+t)

theorem mixed (q w : T → ℤ) (k : T) :
    ∑ s, scan q w s * w (s+k) = ∑ t, q t * auto w (t-k) := by
  simp only [scan, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  unfold auto
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight k)]
  have e (s : T) : Equiv.addRight k s = s+k := rfl
  simp only [mul_sum, e, add_assoc, add_sub_cancel, mul_assoc]

theorem energy (q w : T → ℤ) :
    ∑ s, scan q w s ^ 2 = ∑ t, auto q t * auto w t := by
  have he (s : T) : scan q w s ^ 2 = ∑ k, q k * (scan q w s * w (s+k)) := by
    rw [sq]
    conv_lhs => rhs; rw [scan]
    rw [mul_sum]
    exact sum_congr rfl fun k _ => mul_left_comm _ _ _
  simp_rw [he]
  rw [sum_comm]
  simp_rw [← mul_sum, mixed, mul_sum]
  have hp (k : T) : ∑ t, q k * (q t * auto w (t-k)) =
      ∑ t, q (k+t) * q k * auto w t := by
    rw [← Equiv.sum_comp (Equiv.addLeft k)]
    have e (s : T) : Equiv.addLeft k s = k+s := rfl
    simp only [e, add_sub_cancel_left, mul_assoc, mul_left_comm]
  simp_rw [hp]
  rw [sum_comm]
  simp only [auto, sum_mul]

theorem scan_bound (q r w : T → ℤ) (k : T)
    (h : ∑ t, (auto q t + auto r t) * auto w t = 50 * auto w 0) :
    (∑ t, q t * auto w (t+k)) ^ 2 ≤ 50 * (auto w 0)^2 := by
  have he : ∑ s, scan q w s ^ 2 ≤ 50 * auto w 0 := by
    simp only [add_mul, sum_add_distrib, ← energy] at h
    rw [← h]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  have hu : ∑ s, w (s+(-k)) ^ 2 = auto w 0 := by
    rw [auto]
    conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (-k))]
    simp only [add_zero, sq]
    rfl
  have hh := sum_mul_sq_le_sq_mul_sq univ (scan q w) (fun s => w (s+(-k)))
  rw [hu, mixed] at hh
  simp only [sub_neg_eq_add] at hh
  rw [sq (auto w 0), ← mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_right he
    (hu ▸ sum_nonneg fun _ _ => sq_nonneg _))

end ConductorDescent.Pentagon.Positive
