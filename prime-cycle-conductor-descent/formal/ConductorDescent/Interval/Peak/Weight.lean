module

import ConductorDescent.Interval.Peak.Minor
public import ConductorDescent.Interval.Peak.Compress
import ConductorDescent.Interval.Peak.Trace
import Mathlib.Tactic.Linarith

/-!
# Summing the minor inequalities over all frequencies
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [CommGroup G] [Fintype G]

namespace Full

open Matrix
open scoped Matrix ComplexOrder

namespace Harmonic

variable {k : Bool → Bool → G → ℝ}

variable (h : Setup k)
include h

theorem mass : ∑ χ, ‖view k true false χ‖ ≤ 3 := by
  have point (χ : Char G) :
      2 * ‖view k true false χ‖ ≤ (view k true true χ).re + (view k false false χ).re :=
    midpoint (psd h χ)
  have eq (i : Bool) : ∑ χ, (view k i i χ).re = 3 := by
    simp only [← Complex.re_sum,view,Dual.total,Complex.ofReal_re]
    exact h.diagonal i
  have le := sum_le_sum (s := univ) (fun χ _ => point χ)
  rw [← mul_sum,sum_add_distrib,eq,eq] at le
  linarith

private theorem auto (i : Bool) {χ : Char G} (ne : χ ≠ 0) :
    (Fintype.card G:ℝ) * ∑ ψ, (view k i i ψ).re * (view k i i (χ-ψ)).re ≤ Setup.cost k i := by
  let f (t : Additive G) := k i i (Additive.toMul t)
  have r := Dual.ripple f ne
  have eql : ∑ t, |f t ^ 2 - 1| = Setup.cost k i :=
    Equiv.sum_comp Additive.toMul (fun t => |Setup.residual k i t|)
  rw [eql,Fintype.card_additive] at r
  apply le_trans _ r
  apply le_of_eq_of_le _ (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (Nat.cast_nonneg _))
  congr 1
  have v (ψ : Char G) : ((view k i i ψ).re : ℂ) = Dual.coeff f ψ := scalar (psd h ψ) i
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro ψ _
  rw [← v,← v,← Complex.ofReal_mul,Complex.ofReal_re]

theorem pairs {χ : Char G} (ne : χ ≠ 0) :
    (Fintype.card G:ℝ) * ∑ ψ, ‖view k true false ψ * view k true false (χ-ψ)‖ ≤ 16 := by
  have point (ψ : Char G) :
      2 * ‖view k true false ψ * view k true false (χ-ψ)‖ ≤
        (view k true true ψ).re * (view k true true (χ-ψ)).re +
        (view k false false ψ).re * (view k false false (χ-ψ)).re := by
    rw [norm_mul]
    exact paired (psd h ψ) (psd h (χ-ψ))
  have le := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun ψ _ => point ψ))
    (Nat.cast_nonneg (α := ℝ) (Fintype.card G))
  rw [← mul_sum,sum_add_distrib,mul_add] at le
  linarith only [le,auto h true ne,auto h false ne,h.cap]

end Harmonic

end Full

end ConductorDescent.Interval.Peak
