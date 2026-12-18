module

public import ConductorDescent.NineMotion.Middle.Weights
public import ConductorDescent.NineMotion.Middle.Positive
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Pairing opposite lags

Index 0 below means lag 1, and index 13 means lag 14.
For every time dilation and its negative the same symmetric
part has to dominate the absolute skew part.
-/

public section

namespace ConductorDescent.NineMotion.Middle

open Finset

/-- Convert index i below fourteen to its positive lag i + 1. -/
@[expose] def lag (i : ℕ) : Site := ↑(i+1)

theorem lag_ne {i : ℕ} (hi : i < 14) : lag i ≠ 0 := by
  intro he
  have h := congrArg ZMod.val he
  rw [lag, ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at h
  omega

theorem paired (f : Weights) :
    (∑ i, f i) = f 0 + ∑ i ∈ range 14, (f (lag i) + f (-lag i)) := by
  rw [← addUp_sites, addUp_sum, sum_range_succ' _ 28,
      sum_range_add _ 14 14, add_comm, Nat.cast_zero, sum_add_distrib]
  congr 2
  rw [← sum_range_reflect (fun j => f (↑(14+j+1))) 14]
  refine sum_congr rfl fun i hi => ?_
  replace hi := mem_range.mp hi
  congr 1
  apply eq_neg_iff_add_eq_zero.mpr
  rw [lag, ← Nat.cast_add, show 14+(14-1-i)+1+(i+1)=29 by omega]
  decide

/-- Sum of the profile values at opposite lags. -/
@[expose] def evenPart (v : Weights) (i : ℕ) := v (lag i) + v (-lag i)
/-- Difference of the profile values at opposite lags. -/
@[expose] def skewPart (v : Weights) (i : ℕ) := v (lag i) - v (-lag i)

/-- Sum of the two kernel coefficients after dilation by d. -/
@[expose] def sym (d : Site) (i : ℕ) : ℤ := kernel (d*lag i) + kernel (-(d*lag i))
/-- Difference of the two kernel coefficients after dilation by d. -/
@[expose] def alt (d : Site) (i : ℕ) : ℤ := kernel (d*lag i) - kernel (-(d*lag i))

/-- Symmetric part of the paired test, including the zero-lag contribution. -/
@[expose] def symmetric (v : Weights) (d : Site) : ℤ :=
  6072 + ∑ i ∈ range 14, evenPart v i * sym d i

/-- Antisymmetric part of the paired test. -/
@[expose] def skewed (v : Weights) (d : Site) : ℤ :=
  ∑ i ∈ range 14, skewPart v i * alt d i

variable {m : ℤ} {v : Weights} {d : Site}

theorem spectral (h : Conditions m v) (hd : d ≠ 0) :
    0 ≤ ∑ i, v i * kernel (d*i) := by
  simp_rw [← change_test hd]
  exact h.positive _ _ ((change hd _).trans first_zero) ((change hd _).trans second_zero)

theorem split_spectrum (h : Conditions m v) (d : Site) :
    2*(∑ i, v i * kernel (d*i)) = symmetric v d + skewed v d := by
  rw [paired, mul_zero, h.at_zero, at_zero, symmetric, skewed, add_assoc,
      ← sum_add_distrib, mul_add, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [evenPart, skewPart, sym, alt, mul_neg]
  ring

theorem dominance (h : Conditions m v) (hd : d ≠ 0) :
    |skewed v d| ≤ symmetric v d := by
  have a := spectral h hd
  have b := spectral h (neg_ne_zero.mpr hd)
  have x := split_spectrum h d
  have y := split_spectrum h (-d)
  have he : symmetric v (-d) = symmetric v d := by
    simp only [symmetric, sym, neg_mul, neg_neg, add_comm (kernel (-_))]
  have hf : skewed v (-d) = -skewed v d := by
    simp only [skewed, alt, neg_mul, neg_neg, ← neg_sub (kernel _) (kernel (-_)), mul_neg,
      sum_neg_distrib]
  rw [he,hf] at y
  exact abs_le.mpr ⟨by omega, by omega⟩

theorem sum_sym (hd : d ≠ 0) : ∑ i ∈ range 14, sym d i = -1012 := by
  have hh := (change hd _).trans kernel_zero
  rw [paired, mul_zero, at_zero] at hh
  simp only [sym, mul_neg] at hh ⊢
  omega

end ConductorDescent.NineMotion.Middle
