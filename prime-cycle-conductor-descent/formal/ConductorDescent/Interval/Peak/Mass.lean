module

public import ConductorDescent.Interval.Peak.Setup
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith

/-!
# Absolute row sums of the entrywise square
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Full

open Matrix
open scoped ComplexOrder

namespace Setup

variable {k : Bool → Bool → G → ℝ}

/-- Within one diagonal block, deviations of the squared entries from one. -/
@[expose]
def residual (k : Bool → Bool → G → ℝ) (i : Bool) (t : G) : ℝ := k i i t ^ 2 - 1

/-- Sum of the signed deviations of the squared diagonal block entries from one. -/
@[expose]
noncomputable def excess (k : Bool → Bool → G → ℝ) (i : Bool) : ℝ :=
  ∑ t, residual k i t

/-- Sum of absolute deviations of the squared diagonal block entries from one. -/
@[expose]
noncomputable def cost (k : Bool → Bool → G → ℝ) (i : Bool) : ℝ :=
  ∑ t, |residual k i t|

variable (h : Setup k)
include h

theorem symm (i j : Bool) (t : G) : k j i t⁻¹ = k i j t := by
  have e := h.psd.isHermitian.apply (i,1) (j,t)
  simpa [block] using e

theorem within (i : Bool) : cost k i + excess k i = 16 := by
  classical
  unfold cost excess
  rw [← sum_add_distrib,sum_eq_single 1]
  · rw [residual,h.diagonal]
    norm_num
  · intro t _ ne
    have bound := abs_le.mp (h.off i t ne)
    have neg : residual k i t ≤ 0 := by
      unfold residual
      nlinarith [bound.1,bound.2]
    rw [abs_of_nonpos neg,neg_add_cancel]
  simp

theorem cost_pos (i : Bool) : 0 < cost k i := by
  apply Finset.sum_pos' (fun t _ => abs_nonneg _)
  refine ⟨1,mem_univ _,?_⟩
  rw [residual,h.diagonal]
  norm_num

theorem row (x : Bool × G) (j : Bool) :
    ∑ t, block k x (j,t) = 1 := by
  have e := Equiv.sum_comp (Equiv.mulLeft x.2⁻¹) (k x.1 j)
  simp only [Equiv.coe_mulLeft] at e
  simp only [block,of_apply,← Complex.ofReal_sum]
  rw [e,h.rows,Complex.ofReal_one]

theorem square_row (x : Bool × G) (j : Bool) :
    ∑ t, block k x (j,t)^2 =
      Fintype.card G + (if x.1 = j then (excess k j:ℂ) else 0) := by
  have e := Equiv.sum_comp (Equiv.mulLeft x.2⁻¹) (fun t => (k x.1 j t)^2)
  simp only [Equiv.coe_mulLeft] at e
  simp only [block,of_apply,← Complex.ofReal_pow,← Complex.ofReal_sum]
  rw [e]
  by_cases eq : x.1 = j
  · rw [ite_eq_left eq,eq,excess]
    simp only [residual,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,
      Complex.ofReal_sub,Complex.ofReal_natCast]
    ring
  rw [ite_eq_right eq]
  simp [fun t => h.sign _ _ eq t]

end Setup

end Full

end ConductorDescent.Interval.Peak
