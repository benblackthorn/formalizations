module

public import BHP3Bucket

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/- The transform is over the FIVE exponent bins. The u=0 term is
kept in the inverse; the other four tests alone force a constant. -/
namespace BHP3Rect.Stack

variable {I : Type} [Fintype I] {χ : Phase ℂ}

theorem period_sum (hn : χ.val 1 ≠ 1) {a : F} (ha : a ≠ 0) :
    (∑ u : F, χ.val (u*a)) = 0 := by
  obtain ⟨b,hb⟩ := Paired.every_unit a ha
  let e : F ≃ F :=
    { toFun := fun u => u*a
      invFun := fun u => u*b
      left_inv := fun u => by change u*a*b = u; rw [mul_assoc,hb,mul_one]
      right_inv := fun u => by change u*b*a = u; rw [mul_assoc,mul_comm b a,hb,mul_one] }
  exact (Equiv.sum_comp e χ.val).trans (Gauss.phase_zero χ hn)

theorem bucket_inverse (hn : χ.val 1 ≠ 1) (s : I → F) (x : I → ℂ) (a : F) :
    5 * bucket s x a = ∑ u : F, χ.val (-(u*a)) * signal χ s x u := by
  simp only [signal,bucket,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have h (u : F) : -(u*a) + u*s j = u*(s j-a) := by ring1
  simp only [← mul_assoc,← χ.add,h,← Finset.sum_mul]
  by_cases hja : s j = a
  · simp [hja,χ.zero,show Fintype.card F = 5 by decide]
  · rw [ite_eq_right hja,period_sum hn (sub_ne_zero.mpr hja),zero_mul,mul_zero]

theorem flat_iff (hn : χ.val 1 ≠ 1) (s : I → F) (x : I → ℂ) :
    (∀ u : F, u ≠ 0 → signal χ s x u = 0) ↔
      ∀ a : Cut, bucket s x a.val = bucket s x 4 := by
  constructor
  · intro h a
    have h0 (t : F) : 5 * bucket s x t = signal χ s x 0 := by
      rw [bucket_inverse hn,Finset.sum_eq_single 0]
      · rw [zero_mul,neg_zero,χ.zero,one_mul]
      · intro u _ hu
        rw [h u hu,mul_zero]
      · simp
    have h5 : (5 : ℂ) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using
        (Nat.cast_ne_zero.mpr (by decide : (5 : ℕ) ≠ 0) : ((5 : ℕ) : ℂ) ≠ 0)
    exact mul_left_cancel₀ h5 ((h0 a.val).trans (h0 4).symm)
  · intro h u hu
    have hc (t : F) : bucket s x t = bucket s x 4 := by
      by_cases ht : t = 4
      · rw [ht]
      · exact h ⟨t,ht⟩
    rw [bucket_expand]
    calc
      _ = ∑ t : F, χ.val (t*u) * bucket s x 4 :=
        Finset.sum_congr rfl (fun t _ => by rw [hc t,mul_comm u t])
      _ = 0 := by rw [← Finset.sum_mul,period_sum hn hu,zero_mul]

end BHP3Rect.Stack
